/*
 * sg_recount.c: a second, separate count of the Sophie Germain primes
 * p <= x (p and 2p + 1 both prime) at each checkpoint x, with the sum of
 * 1/p enclosed between two exact integers divided by 10^30.
 *
 * Written by an AI system. It takes another route than sieve_a.c:
 *
 * - No residue classes. For each segment of odd p, a plain sieve of
 *   Eratosthenes marks the composite odd numbers in the p range, and a
 *   second plain sieve marks the composite odd numbers in the range of
 *   2p + 1. Every odd prime r with r * r <= the range's top strikes its
 *   odd multiples from max(r * r, the first odd multiple in range). An
 *   odd n > 1 survives exactly when it is prime.
 * - Each range is a bit array, one bit per odd number. Each thread takes
 *   one run of consecutive segments of a checkpoint's interval; a
 *   prime's next multiple (its cursor) is found by division once, at
 *   the first segment that uses the prime, and then carried from
 *   segment to segment, so the large primes cost no division per
 *   segment. Primes below SUB strike block by block of SUB bits, so
 *   their crossings stay in the first-level cache.
 * - p is counted when p survives in the first range and 2p + 1 in the
 *   second. 2 is added separately (2 * 2 + 1 = 5); 1 is struck.
 * - The scale is 10^30, not 2^96: floor(10^30 / p) and ceil(10^30 / p)
 *   are added into two unsigned 128-bit sums. Since S < 2, the sums
 *   stay below 2 * 10^30 < 2^101. Then SF / 10^30 <= S(x) <= SC / 10^30
 *   exactly. Of the Sophie Germain primes only 2 and 5 divide 10^30, so
 *   SC - SF = count - 2 once x >= 5 (count - 1 below 5).
 *
 * Output: a tab-separated header, then one line per checkpoint, in
 * increasing order, each flushed when its interval ends:
 *   x  count  floor_e30  ceil_e30  largest  seconds
 *
 * Planted wrong answers (-P, for tests only):
 *   1  the range of 2p + 1 is not struck by 5 (too many survive);
 *   2  the Sophie Germain prime 29 is dropped (a prime left out).
 *
 * Build: cc -O2 -std=c11 [-fopenmp] -o sg_recount sg_recount.c. Without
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

#define MAX_X 100000000000000ULL /* 10^14 */
#define MAX_CHECKPOINTS 256

static const char *USAGE =
    "usage: sg_recount [-x X] [-c LIST] [-s SEG] [-u SUB] [-t THREADS]\n"
    "                  [-P PLANT] [-o OUTFILE] [-h]\n"
    "  -x, --max X          the largest x (default 1000), at most 10^14\n"
    "  -c, --checkpoints L  comma-separated checkpoints, each <= X\n"
    "                       (default 10, 100, ... up to X, with 2*10^12\n"
    "                       and 5*10^12 when <= X, and X)\n"
    "  -s, --segment SEG    odd p per work segment (default 2^22)\n"
    "  -u, --sub SUB        bits per cache block (default 2^17); primes\n"
    "                       below SUB strike block by block\n"
    "  -t, --threads T      OpenMP threads (default: the runtime's)\n"
    "  -P, --plant PLANT    0 none (default); 1 the range of 2p + 1 not\n"
    "                       struck by 5; 2 the prime 29 dropped\n"
    "  -o, --outfile FILE   write the table here (default stdout)\n"
    "  -h, --help           print this help and exit 0\n"
    "Exits 0 done; 2 a refused option or value; 3 out of memory;\n"
    "4 an output write failed.\n";

static int plant = 0;
static const u128 E30 = (u128)1000000000000000ULL * 1000000000000000ULL;

static u64 isqrt64(u64 v)
{
    u64 r = 0;
    while ((r + 1) <= v / (r + 1))
        r++;
    return r;
}

/* A faster integer square root for large v: Newton's method, checked. */
static u64 root(u64 v)
{
    u64 r, s;
    if (v < 1000000)
        return isqrt64(v);
    r = v;
    s = (r + v / r) / 2;
    while (s < r) {
        r = s;
        s = (r + v / r) / 2;
    }
    while (r * r > v)
        r--;
    while ((r + 1) * (r + 1) <= v)
        r++;
    return r;
}

/* The odd primes 3 <= r <= lim, by a plain sieve of Eratosthenes. */
static u32 *odd_primes(u64 lim, u64 *count)
{
    unsigned char *c = calloc(lim + 2, 1);
    u32 *p;
    u64 i, j, n = 0;
    if (!c)
        return NULL;
    for (i = 3; i * i <= lim; i += 2)
        if (!c[i])
            for (j = i * i; j <= lim; j += 2 * i)
                c[j] = 1;
    for (i = 3; i <= lim; i += 2)
        n += !c[i];
    p = malloc((n ? n : 1) * sizeof *p);
    if (!p) {
        free(c);
        return NULL;
    }
    n = 0;
    for (i = 3; i <= lim; i += 2)
        if (!c[i])
            p[n++] = (u32)i;
    free(c);
    *count = n;
    return p;
}

/* The index in buf (number lo + 2i) of the first odd multiple of r to
 * strike: max(r * r, the least odd multiple of r >= lo). */
static u64 start_index(u64 lo, u64 r)
{
    u64 m = r * r;
    if (m < lo) {
        m = (lo + r - 1) / r * r;
        if (!(m & 1))
            m += r;
    }
    return (m - lo) / 2;
}

/* One range's cursors for one thread's run of segments: cur[k] is the
 * index of the next odd multiple of pr[k] to strike, set for k < ninit. */
struct cursors {
    u32 *cur;
    u64 ninit;
};

static void clear_bit(u64 *w, u64 j)
{
    w[j >> 6] &= ~((u64)1 << (j & 63));
}

static int get_bit(const u64 *w, u64 j)
{
    return (int)((w[j >> 6] >> (j & 63)) & 1);
}

/* Strike the composite odd numbers among lo, lo + 2, ..., lo + 2(n - 1)
 * (lo odd): bit i of w is 1 when lo + 2i is prime or 1, 0 when
 * composite. Primes of pr[0..np) with r * r beyond the top are not used.
 * skip names one prime not to use (the planted build), 0 for none. Then
 * each used cursor is moved to the next segment, which starts `shift`
 * entries on, at lo + 2 * shift. */
static void sieve_odd(u64 lo, u64 n, u64 shift, const u32 *pr, u64 np,
                      u64 sub, u32 skip, u64 *w, struct cursors *c)
{
    u64 top = lo + 2 * (n - 1), k, b, j, nuse = 0, nsmall = 0;
    u32 *cur = c->cur;
    memset(w, 0xff, (n + 63) / 64 * sizeof *w);
    while (nuse < np && (u64)pr[nuse] * pr[nuse] <= top)
        nuse++;
    while (nsmall < nuse && pr[nsmall] < sub)
        nsmall++;
    for (k = c->ninit; k < nuse; k++)
        cur[k] = (u32)start_index(lo, pr[k]);
    if (nuse > c->ninit)
        c->ninit = nuse;
    for (b = 0; b < n; b += sub) {
        u64 e = b + sub < n ? b + sub : n;
        for (k = 0; k < nsmall; k++) {
            u64 r = pr[k];
            if (r == skip)
                continue;
            for (j = cur[k]; j < e; j += r)
                clear_bit(w, j);
            cur[k] = (u32)j;
        }
    }
    for (k = nsmall; k < nuse; k++) {
        u64 r = pr[k];
        if (r == skip)
            continue;
        for (j = cur[k]; j < n; j += r)
            clear_bit(w, j);
        cur[k] = (u32)j;
    }
    /* Each used cursor j now names the first odd multiple at index
     * >= n. The next segment starts `shift` entries on, and shift is n
     * (the p range) or n + 1 (the range of 2p + 1), so j >= shift - 1;
     * at j = shift - 1 the next multiple is r entries further. */
    for (k = 0; k < nuse; k++) {
        u64 r = pr[k];
        if (r == skip)
            continue;
        j = cur[k];
        cur[k] = (u32)(j >= shift ? j - shift : j + r - shift);
    }
}

struct res {
    u64 count, largest;
    u128 sf, sc;
};

/* Count the Sophie Germain primes among the n odd p from lo (odd). The
 * next segment of the run starts at lo + 2n: n entries on in the p
 * range, and 2n in the range of 2p + 1, which holds 2n - 1 entries. */
static void segment(u64 lo, u64 n, const u32 *pr, u64 np, u64 sub,
                    u64 *bp, u64 *bq, struct cursors *cp,
                    struct cursors *cq, struct res *out)
{
    u64 i;
    sieve_odd(lo, n, n, pr, np, sub, 0, bp, cp);
    if (lo == 1)
        clear_bit(bp, 0); /* 1 is not prime */
    /* 2p + 1 for p = lo + 2i is 2lo + 1 + 4i: index 2i from 2lo + 1 */
    sieve_odd(2 * lo + 1, 2 * n - 1, 2 * n, pr, np, sub,
              plant == 1 ? 5 : 0, bq, cq);
    out->count = 0;
    out->largest = 0;
    out->sf = 0;
    out->sc = 0;
    for (i = 0; i < n; i++) {
        u64 p;
        u128 f;
        if (!get_bit(bp, i) || !get_bit(bq, 2 * i))
            continue;
        p = lo + 2 * i;
        if (plant == 2 && p == 29)
            continue;
        f = E30 / p;
        out->count++;
        out->sf += f;
        out->sc += f + (E30 % p != 0);
        out->largest = p;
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
    if (!a || !*a || *a < '0' || *a > '9')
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
    u64 x = 1000, seg = (u64)1 << 22, sub = (u64)1 << 17, threads = 0;
    u64 cps[MAX_CHECKPOINTS], ncp = 0, v, np, k, prev, cur_max;
    const char *cplist = NULL, *outname = NULL;
    FILE *out = stdout;
    u32 *pr;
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
            if (parse_u64(optarg, &seg) || seg < 1 || seg > ((u64)1 << 30))
                goto refuse;
            break;
        case 'u':
            if (parse_u64(optarg, &sub) || sub < 1 || sub > ((u64)1 << 30))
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
        if (!*p)
            goto refuse;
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
    ncp = v;
    cur_max = cps[ncp - 1];
#ifdef _OPENMP
    if (threads)
        omp_set_num_threads((int)threads);
#endif
    if (outname && !(out = fopen(outname, "w"))) {
        perror(outname);
        return 4;
    }
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pr = odd_primes(root(2 * cur_max + 1), &np);
    if (!pr) {
        fputs("out of memory\n", stderr);
        return 3;
    }
    if (fputs("x\tcount\tfloor_e30\tceil_e30\tlargest\tseconds\n", out) ==
        EOF)
        return 4;
    prev = 0;
    for (k = 0; k < ncp; k++) {
        u64 a = prev, b = cps[k];
        /* odd p with a < p <= b */
        u64 lo = a + 1 + !((a + 1) & 1), hi = b & 1 ? b : b - 1;
        u64 nodd = hi >= lo ? (hi - lo) / 2 + 1 : 0, g; /* g: the sums */
        u64 nseg = nodd ? (nodd + seg - 1) / seg : 0;
        struct res *r = calloc(nseg ? nseg : 1, sizeof *r);
        int oom = 0;
        if (!r) {
            fputs("out of memory\n", stderr);
            return 3;
        }
        if (a < 2 && 2 <= b) {
            tot.count++;
            tot.sf += E30 / 2;
            tot.sc += E30 / 2;
            tot.largest = 2;
        }
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            /* this thread's run of consecutive segments [g0, g1) */
            u64 tid = 0, nth = 1, g0, g1, h;
            u64 *bp = malloc((seg + 63) / 64 * sizeof *bp);
            u64 *bq = malloc((2 * seg + 63) / 64 * sizeof *bq);
            struct cursors cp = {malloc((np ? np : 1) * sizeof(u32)), 0};
            struct cursors cq = {malloc((np ? np : 1) * sizeof(u32)), 0};
#ifdef _OPENMP
            tid = (u64)omp_get_thread_num();
            nth = (u64)omp_get_num_threads();
#endif
            g0 = nseg * tid / nth;
            g1 = nseg * (tid + 1) / nth;
            if (!bp || !bq || !cp.cur || !cq.cur) {
#ifdef _OPENMP
#pragma omp atomic write
#endif
                oom = 1;
            } else {
                for (h = g0; h < g1; h++) {
                    u64 first = h * seg;
                    u64 n = first + seg < nodd ? seg : nodd - first;
                    segment(lo + 2 * first, n, pr, np, sub, bp, bq, &cp,
                            &cq, &r[h]);
                }
            }
            free(bp);
            free(bq);
            free(cp.cur);
            free(cq.cur);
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
        if (fprintf(out, "%llu\t%llu\t", (unsigned long long)b,
                    (unsigned long long)tot.count) < 0 ||
            put_u128(out, tot.sf) || fputc('\t', out) == EOF ||
            put_u128(out, tot.sc) ||
            fprintf(out, "\t%llu\t%.3f\n", (unsigned long long)tot.largest,
                    since(&t0)) < 0 ||
            fflush(out))
            return 4;
        prev = b;
    }
    free(pr);
    if (out != stdout && fclose(out))
        return 4;
    return 0;
refuse:
    fputs(USAGE, stderr);
    return 2;
}
