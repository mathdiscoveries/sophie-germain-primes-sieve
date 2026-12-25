/*
 * sg_sieve.c: count the Sophie Germain primes p <= x (p and 2p + 1 both
 * prime) at each checkpoint x, and enclose the partial sum of 1/p
 * between two exact integers divided by 2^96.
 *
 * Written by an AI system. The other sieve, sieve_b.c, uses another method.
 *
 * The sieve. Every Sophie Germain prime above 3 is 5 mod 6 (
 * p = 1 mod 3 puts 3 in 2p + 1, and p odd), so only
 * n = 6i + 5 is held, one byte per index i; 2 and 3 are added apart.
 * For each prime q >= 5 with q * q <= 2X + 1, two classes are removed:
 * n = 0 mod q with n > q (n is then a multiple of q above q, so
 * composite), and n = (q - 1)/2 mod q with n > (q - 1)/2 (then q
 * divides 2n + 1 and 2n + 1 > q, so 2n + 1 is composite). Removing them
 * removes only n that are not Sophie Germain primes, for any q. It
 * removes all of them: a composite n <= X, or a composite 2n + 1 <=
 * 2X + 1, has a prime factor q <= sqrt(2X + 1), and q >= 5 since n = 5
 * mod 6 keeps 2 and 3 out of n and 2n + 1 (n = 5
 * mod 6 gives the classes).
 *
 * The sums. For each survivor p, floor(2^96 / p) and ceil(2^96 / p) are
 * added into two unsigned 128-bit sums. Each term is at most 2^95 and
 * the sum of 1/p over these primes is below 2, so neither sum passes
 * 2^97. Then SF / 2^96 <= S(x) <= SC / 2^96 exactly, where S(x) is the
 * sum of 1/p over Sophie Germain primes p <= x. No floating point.
 *
 * Output: a tab-separated header, then one line per checkpoint, in
 * increasing order, each flushed when its interval ends:
 *   x  count  sum_floor  sum_ceil  largest  utc  seconds
 * counts, sums and largest are cumulative to x; largest is the largest
 * Sophie Germain prime <= x (0 if none); seconds since the start.
 *
 * Planted wrong answers (-P, for tests only):
 *   1  the class (q - 1)/2 of q = 7 is not removed (too many survive);
 *   2  the survivor 83 is dropped (a prime left out).
 *
 * Build: cc -O2 -std=c11 [-fopenmp] -o sg_sieve sg_sieve.c. Without
 * OpenMP it runs on one thread. It draws no random number.
 */
#define _POSIX_C_SOURCE 200809L
#include <getopt.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;

#define MAX_X 1000000000000000ULL /* 10^15 */
#define MAX_CHECKPOINTS 1024

static const char *USAGE =
    "usage: sg_sieve [-x X] [-c LIST] [-s SEG] [-u SUB] [-t THREADS]\n"
    "                [-P PLANT] [-o OUTFILE] [-h]\n"
    "  -x, --max X          the largest x (default 1000), at most 10^15\n"
    "  -c, --checkpoints L  comma-separated checkpoints, each <= X\n"
    "                       (default 10^1, 10^2, ... up to X, with\n"
    "                       2*10^12 and 5*10^12 when <= X, and X)\n"
    "  -s, --segment SEG    indices per work segment (default 2^24)\n"
    "  -u, --sub SUB        indices per cache block within a segment\n"
    "                       (default 2^18); primes below SUB are carried\n"
    "                       block to block\n"
    "  -t, --threads T      OpenMP threads (default: the runtime's)\n"
    "  -P, --plant PLANT    0 none (default); 1 skip q = 7's class\n"
    "                       (q - 1)/2; 2 drop the survivor 83\n"
    "  -o, --outfile FILE   write the table here (default stdout)\n"
    "  -h, --help           print this help and exit 0\n"
    "Exits 0 done; 2 a refused option or value; 3 out of memory;\n"
    "4 an output write failed.\n";

static int plant = 0;

/* The index of the smallest n = 6i + 5 with n > a. */
static u64 idx_after(u64 a)
{
    return a < 5 ? 0 : (a - 5) / 6 + 1;
}

static u64 isqrt64(u64 v)
{
    u64 r = 0, b = (u64)1 << 62;
    while (b > v)
        b >>= 2;
    while (b) {
        if (v >= r + b) {
            v -= r + b;
            r = (r >> 1) + b;
        } else {
            r >>= 1;
        }
        b >>= 2;
    }
    return r;
}

/* The primes 5 <= q <= lim, by a plain sieve of Eratosthenes. */
static u32 *small_primes(u64 lim, u64 *count)
{
    unsigned char *c = calloc(lim + 1, 1);
    u32 *p;
    u64 i, j, n = 0;
    if (!c)
        return NULL;
    for (i = 2; i * i <= lim; i++)
        if (!c[i])
            for (j = i * i; j <= lim; j += i)
                c[j] = 1;
    for (i = 5; i <= lim; i++)
        n += !c[i];
    p = malloc((n ? n : 1) * sizeof *p);
    if (!p) {
        free(c);
        return NULL;
    }
    n = 0;
    for (i = 5; i <= lim; i++)
        if (!c[i])
            p[n++] = (u32)i;
    free(c);
    *count = n;
    return p;
}

/* Per prime: q, and for each class its residue of i mod q and the
 * least index it may remove (past its exception). */
struct sp {
    u32 q;
    u32 r0, rh; /* i = r0 mod q gives n = 0 mod q; rh: q | 2n + 1 */
    u64 j0, jh; /* idx_after(q), idx_after((q - 1)/2) */
};

static u64 inv_mod(u64 a, u64 m)
{
    /* a and m coprime, m > 1: extended Euclid on signed values */
    long long t = 0, nt = 1, r = (long long)m, nr = (long long)(a % m);
    while (nr) {
        long long k = r / nr, x;
        x = t - k * nt;
        t = nt;
        nt = x;
        x = r - k * nr;
        r = nr;
        nr = x;
    }
    return (u64)(t < 0 ? t + (long long)m : t);
}

static struct sp *prepare(const u32 *pr, u64 np)
{
    struct sp *s = malloc((np ? np : 1) * sizeof *s);
    u64 k;
    if (!s)
        return NULL;
    for (k = 0; k < np; k++) {
        u64 q = pr[k], inv6 = inv_mod(6, q), h = (q - 1) / 2;
        /* 6i + 5 = r mod q  <=>  i = (r - 5) * inv6 mod q */
        s[k].q = (u32)q;
        s[k].r0 = (u32)(((q - 5 % q) % q) * inv6 % q);
        s[k].rh = (u32)(((h + q - 5 % q) % q) * inv6 % q);
        s[k].j0 = idx_after(q);
        s[k].jh = idx_after(h);
    }
    return s;
}

/* The first index j >= max(lo, jmin) with j = r mod q. */
static u64 first(u64 lo, u64 jmin, u64 r, u64 q)
{
    u64 j = lo > jmin ? lo : jmin;
    return j + (r + q - j % q) % q;
}

struct res {
    u64 count, largest;
    u128 sf, sc;
};

/* Sieve indices [lo, hi) with every prime of s[0..np) and fold the
 * survivors into *out. buf holds hi - lo bytes; cur holds 2 * nsmall
 * words. */
static void segment(u64 lo, u64 hi, const struct sp *s, u64 np,
                    u64 nsmall, u64 sub, unsigned char *buf, u64 *cur,
                    struct res *out)
{
    const u128 scale = (u128)1 << 96;
    u64 len = hi - lo, k, b, i;
    memset(buf, 1, len);
    for (k = 0; k < nsmall; k++) {
        cur[2 * k] = first(lo, s[k].j0, s[k].r0, s[k].q);
        cur[2 * k + 1] = first(lo, s[k].jh, s[k].rh, s[k].q);
    }
    for (b = lo; b < hi; b += sub) {
        u64 e = b + sub < hi ? b + sub : hi;
        for (k = 0; k < nsmall; k++) {
            u64 q = s[k].q, j;
            for (j = cur[2 * k]; j < e; j += q)
                buf[j - lo] = 0;
            cur[2 * k] = j;
            if (plant == 1 && q == 7)
                continue;
            for (j = cur[2 * k + 1]; j < e; j += q)
                buf[j - lo] = 0;
            cur[2 * k + 1] = j;
        }
    }
    for (k = nsmall; k < np; k++) {
        u64 q = s[k].q, j;
        for (j = first(lo, s[k].j0, s[k].r0, q); j < hi; j += q)
            buf[j - lo] = 0;
        if (plant == 1 && q == 7)
            continue;
        for (j = first(lo, s[k].jh, s[k].rh, q); j < hi; j += q)
            buf[j - lo] = 0;
    }
    out->count = 0;
    out->largest = 0;
    out->sf = 0;
    out->sc = 0;
    for (i = 0; i < len; i++) {
        u64 n;
        u128 f;
        if (!buf[i])
            continue;
        n = 6 * (lo + i) + 5;
        if (plant == 2 && n == 83)
            continue;
        f = scale / n;
        out->count++;
        out->sf += f;
        out->sc += f + (scale - f * n != 0);
        out->largest = n;
    }
}

static int put_u128(FILE *f, u128 v)
{
    char d[48];
    int n = 0;
    do {
        d[n++] = (char)('0' + (int)(v % 10));
        v /= 10;
    } while (v);
    while (n)
        if (fputc(d[--n], f) == EOF)
            return -1;
    return 0;
}

static double since(const struct timespec *t0)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)(t.tv_sec - t0->tv_sec) +
           (double)(t.tv_nsec - t0->tv_nsec) / 1e9;
}

static int parse_u64(const char *a, u64 *v)
{
    char *end;
    unsigned long long x;
    if (!a || !*a || *a == '-')
        return -1;
    x = strtoull(a, &end, 10);
    if (*end)
        return -1;
    *v = (u64)x;
    return 0;
}

static int cmp_u64(const void *a, const void *b)
{
    u64 x = *(const u64 *)a, y = *(const u64 *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv)
{
    static const struct option longs[] = {
        {"max", required_argument, 0, 'x'},
        {"checkpoints", required_argument, 0, 'c'},
        {"segment", required_argument, 0, 's'},
        {"sub", required_argument, 0, 'u'},
        {"threads", required_argument, 0, 't'},
        {"plant", required_argument, 0, 'P'},
        {"outfile", required_argument, 0, 'o'},
        {"help", no_argument, 0, 'h'},
        {0, 0, 0, 0}};
    u64 x = 1000, seg = (u64)1 << 24, sub = (u64)1 << 18, threads = 0;
    u64 cps[MAX_CHECKPOINTS], ncp = 0, v, np, nsmall, k, prev;
    const char *cplist = NULL, *outname = NULL;
    FILE *out = stdout;
    u32 *pr;
    struct sp *s;
    struct timespec t0;
    struct res tot = {0, 0, 0, 0};
    int c;
    while ((c = getopt_long(argc, argv, "x:c:s:u:t:P:o:h", longs, 0)) != -1) {
        switch (c) {
        case 'x':
            if (parse_u64(optarg, &x) || x < 1 || x > MAX_X)
                goto refuse;
            break;
        case 'c':
            cplist = optarg;
            break;
        case 's':
            if (parse_u64(optarg, &seg) || seg < 1 || seg > ((u64)1 << 32))
                goto refuse;
            break;
        case 'u':
            if (parse_u64(optarg, &sub) || sub < 1 || sub > ((u64)1 << 32))
                goto refuse;
            break;
        case 't':
            if (parse_u64(optarg, &threads) || threads < 1 || threads > 4096)
                goto refuse;
            break;
        case 'P':
            if (parse_u64(optarg, &v) || v > 2)
                goto refuse;
            plant = (int)v;
            break;
        case 'o':
            outname = optarg;
            break;
        case 'h':
            fputs(USAGE, stdout);
            return 0;
        default:
            goto refuse;
        }
    }
    if (optind != argc)
        goto refuse;
    if (cplist) {
        const char *p = cplist;
        while (*p) {
            char tok[32];
            size_t n = strcspn(p, ",");
            if (n == 0 || n >= sizeof tok || ncp == MAX_CHECKPOINTS)
                goto refuse;
            memcpy(tok, p, n);
            tok[n] = 0;
            if (parse_u64(tok, &v) || v < 1 || v > x)
                goto refuse;
            cps[ncp++] = v;
            p += n;
            if (*p == ',' && !*++p)
                goto refuse;
        }
    } else {
        for (v = 10; v <= x; v *= 10) {
            cps[ncp++] = v;
            if (v > MAX_X / 10)
                break;
        }
        if (2000000000000ULL <= x)
            cps[ncp++] = 2000000000000ULL;
        if (5000000000000ULL <= x)
            cps[ncp++] = 5000000000000ULL;
        cps[ncp++] = x;
    }
    qsort(cps, ncp, sizeof cps[0], cmp_u64);
    for (k = 1, v = 1; k < ncp; k++) /* drop repeats */
        if (cps[k] != cps[v - 1])
            cps[v++] = cps[k];
    ncp = ncp ? v : 0;
    if (ncp == 0) /* an empty -c list */
        goto refuse;
    x = cps[ncp - 1];
#ifdef _OPENMP
    if (threads)
        omp_set_num_threads((int)threads);
#endif
    if (outname && !(out = fopen(outname, "w"))) {
        perror(outname);
        return 4;
    }
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pr = small_primes(isqrt64(2 * x + 1), &np);
    s = pr ? prepare(pr, np) : NULL;
    if (!s) {
        fputs("out of memory\n", stderr);
        return 3;
    }
    for (nsmall = 0; nsmall < np && s[nsmall].q < sub; nsmall++)
        ;
    if (fputs("x\tcount\tsum_floor\tsum_ceil\tlargest\tutc\tseconds\n",
              out) == EOF)
        return 4;
    prev = 0;
    for (k = 0; k < ncp; k++) {
        u64 a = prev, b = cps[k], ilo = idx_after(a), ihi = idx_after(b);
        u64 nseg = ihi > ilo ? (ihi - ilo + seg - 1) / seg : 0, g;
        struct res *r = calloc(nseg ? nseg : 1, sizeof *r);
        int oom = 0;
        time_t now;
        char utc[32];
        if (!r) {
            fputs("out of memory\n", stderr);
            return 3;
        }
        /* 2 and 3, the Sophie Germain primes that are not 5 mod 6 */
        if (a < 2 && 2 <= b) {
            tot.count++;
            tot.sf += (u128)1 << 95;
            tot.sc += (u128)1 << 95;
            tot.largest = 2;
        }
        if (a < 3 && 3 <= b) {
            u128 f = ((u128)1 << 96) / 3;
            tot.count++;
            tot.sf += f;
            tot.sc += f + 1;
            tot.largest = 3;
        }
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            unsigned char *buf = malloc(seg);
            u64 *cur = malloc((2 * nsmall + 1) * sizeof *cur);
            if (!buf || !cur) {
#ifdef _OPENMP
#pragma omp atomic write
#endif
                oom = 1;
            } else {
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 1)
#endif
                for (g = 0; g < nseg; g++) {
                    u64 lo = ilo + g * seg;
                    u64 hi = lo + seg < ihi ? lo + seg : ihi;
                    segment(lo, hi, s, np, nsmall, sub, buf, cur, &r[g]);
                }
            }
            free(buf);
            free(cur);
        }
        if (oom) {
            fputs("out of memory\n", stderr);
            return 3;
        }
        for (g = 0; g < nseg; g++) {
            tot.count += r[g].count;
            tot.sf += r[g].sf;
            tot.sc += r[g].sc;
            if (r[g].largest > tot.largest)
                tot.largest = r[g].largest;
        }
        free(r);
        now = time(NULL);
        strftime(utc, sizeof utc, "%Y-%m-%dT%H:%M:%SZ", gmtime(&now));
        if (fprintf(out, "%llu\t%llu\t", (unsigned long long)b,
                    (unsigned long long)tot.count) < 0 ||
            put_u128(out, tot.sf) || fputc('\t', out) == EOF ||
            put_u128(out, tot.sc) ||
            fprintf(out, "\t%llu\t%s\t%.3f\n",
                    (unsigned long long)tot.largest, utc, since(&t0)) < 0 ||
            fflush(out))
            return 4;
        prev = b;
    }
    free(s);
    free(pr);
    if (out != stdout && fclose(out))
        return 4;
    return 0;
refuse:
    fputs(USAGE, stderr);
    return 2;
}
