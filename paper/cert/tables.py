#!/usr/bin/env python3
"""Check the two sieve tables against each other and print the enclosure of
the partial sum S(10^14) that both support.

Usage: tables.py [-a TABLE_A] [-b TABLE_B] [-l LOCAL ...] [-c CERTS] [-h]
  -a, --table-a TABLE_A  sieve A's table (columns x, count, sum_floor,
                         sum_ceil, largest; sums scaled by 2^96)
  -b, --table-b TABLE_B  sieve B's table (columns x, count, floor_e30,
                         ceil_e30, largest; sums scaled by 10^30)
  -l, --local LOCAL      local replays of either program to check row by
                         row against the table of the same kind
  -c, --certs CERTS      sieve A's primality and gap certificates
                         (checked here with exact integer arithmetic)

S(x) is the sum of 1/p over the primes p <= x with 2p + 1 prime. Table A
holds S(x) between sum_floor/2^96 and sum_ceil/2^96, table B between
floor_e30/10^30 and ceil_e30/10^30. The script checks, with exact
fractions only:
  1. at every x in both tables, the counts and the largest primes agree
     and the two enclosures of S(x) intersect;
  2. in table A, sum_ceil - sum_floor = count - 1 at every row with
     x >= 2 (each term but 1/2 is inexact at scale 2^96); in table B,
     ceil_e30 - floor_e30 is at most count - 1 (1/2 and 1/5 are exact at
     scale 10^30);
  3. the rows of every local replay equal the table rows of the same x;
  4. the certificates: for each checkpoint x, the largest p <= x and
     2p + 1 are proved prime (trial division up to the square root for
     n < 10^6, a Pratt certificate checked recursively otherwise), and
     every n = 5 (mod 6) in (p, x] has a recorded proper divisor of n or
     of 2n + 1.
It prints, for every checkpoint of table A, the count, the largest prime
and S(x) truncated to 12 places (checked to be the same at both ends of
the intersection of the enclosures), and the hull of the two enclosures at
x = 10^14, rounded outward to 22 places. The hull is valid when at least one of the two programs is
correct. Exit 0 when every check passes, 1 otherwise.
"""

# Standard Library
import argparse
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
TOP = 10 ** 14


def read_table(path, kind):
    """{x: (count, low, high, largest)} with low <= S(x) <= high."""
    scale = 2 ** 96 if kind == 'a' else 10 ** 30
    out = {}
    with open(path) as handle:
        head = handle.readline().rstrip('\n').split('\t')
        for line in handle:
            cells = dict(zip(head, line.rstrip('\n').split('\t')))
            low = cells['sum_floor' if kind == 'a' else 'floor_e30']
            high = cells['sum_ceil' if kind == 'a' else 'ceil_e30']
            out[int(cells['x'])] = (int(cells['count']),
                                    Fraction(int(low), scale),
                                    Fraction(int(high), scale),
                                    int(cells['largest']), int(low),
                                    int(high))
    return out


def is_prime_small(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_pratt(cert):
    """True when cert proves cert['n'] prime (Lucas-Pratt)."""
    n = cert['n']
    if 'f' not in cert:
        return n < 10 ** 6 and is_prime_small(n)
    a = cert['a']
    prod = 1
    for q, e, sub in cert['f']:
        prod *= q ** e
        if sub is None:
            if not is_prime_small(q):
                return False
        elif sub['n'] != q or not check_pratt(sub):
            return False
    if prod != n - 1 or pow(a, n - 1, n) != 1:
        return False
    return all(pow(a, (n - 1) // q, n) != 1 for q, _, _ in cert['f'])


def check_certs(path, table):
    """[problems] for the largest primes and gaps of table A."""
    bad = []
    with open(path) as handle:
        rows = json.load(handle)['rows']
    seen = set()
    for row in rows:
        x, p = row['x'], row['largest']
        seen.add(x)
        if x not in table or table[x][3] != p:
            bad.append('certs: x %d largest %d not the table row' % (x, p))
        ok = (row['cert_p']['n'] == p and row['cert_q']['n'] == 2 * p + 1
              and check_pratt(row['cert_p']) and check_pratt(row['cert_q'])
              and p <= x)
        if not ok:
            bad.append('certs: x %d: certificate of %d fails' % (x, p))
        witness = {n: d for n, d in row['gap']}
        start = p + 1
        for n in range(start, x + 1):
            if n % 6 != 5:
                continue
            d = witness.get(n)
            good = d is not None and 1 < d and (
                (d < n and n % d == 0)
                or (d < 2 * n + 1 and (2 * n + 1) % d == 0))
            if not good:
                bad.append('certs: x %d: %d has no divisor' % (x, n))
    missing = sorted(set(table) - seen)
    if missing:
        bad.append('certs: no row for x in %s' % missing)
    return bad, len(rows)


def outward(value, places, up):
    scale = 10 ** places
    num = value.numerator * scale
    q, r = divmod(num, value.denominator)
    if up and r:
        q += 1
    sign = '-' if q < 0 else ''
    q = abs(q)
    return '%s%d.%0*d' % (sign, q // scale, places, q % scale)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-a', '--table-a',
                    default=os.path.join(DATA, 'sieve-a-results.tsv'),
                    help="sieve A's table (sums scaled by 2^96)")
    ap.add_argument('-b', '--table-b',
                    default=os.path.join(DATA, 'sieve-b-results.tsv'),
                    help="sieve B's table (sums scaled by 10^30)")
    ap.add_argument('-l', '--local', nargs='*', default=[],
                    help='local replays (kind:path, kind a or b)')
    ap.add_argument('-c', '--certs',
                    default=os.path.join(DATA, 'sieve-a-certs.json'),
                    help="sieve A's certificates")
    args = ap.parse_args(argv)
    table_a = read_table(args.table_a, 'a')
    table_b = read_table(args.table_b, 'b')
    bad = []
    common = sorted(set(table_a) & set(table_b))
    for x in common:
        ca, la, ha, pa = table_a[x][:4]
        cb, lb, hb, pb = table_b[x][:4]
        if (ca, pa) != (cb, pb):
            bad.append('x %d: counts or largest differ' % x)
        if max(la, lb) > min(ha, hb):
            bad.append('x %d: enclosures do not meet' % x)
    for x, row in table_a.items():
        if x >= 2 and row[5] - row[4] != row[0] - 1:
            bad.append('A x %d: width is not count - 1' % x)
    for x, row in table_b.items():
        if row[5] - row[4] > row[0] - 1 or row[5] < row[4]:
            bad.append('B x %d: width above count - 1' % x)
    print('rows: table A %d, table B %d, common %d'
          % (len(table_a), len(table_b), len(common)))
    for spec in args.local:
        kind, path = spec.split(':', 1)
        rows = read_table(path, kind)
        ref = table_a if kind == 'a' else table_b
        for x, row in rows.items():
            if x not in ref or ref[x][:4] != row[:4]:
                bad.append('local %s x %d differs' % (path, x))
        print('local replay %s (%s): %d rows to x = %d, each equal to the '
              'table row' % (os.path.basename(path), kind.upper(), len(rows),
                             max(rows)))
    cert_bad, cert_rows = check_certs(args.certs, table_a)
    bad += cert_bad
    print('certificates: %d checkpoints, largest primes proved and gaps '
          'closed' % cert_rows)
    print('checkpoints (x, count, largest, S(x) truncated to 12 places):')
    for x in sorted(table_a):
        cnt, lo, hi, big = table_a[x][:4]
        if x in table_b:
            lo, hi = max(lo, table_b[x][1]), min(hi, table_b[x][2])
        low12, high12 = outward(lo, 12, False), outward(hi, 12, False)
        if low12 != high12:
            bad.append('x %d: 12-place truncation not determined' % x)
        print('  %d\t%d\t%d\t%s' % (x, cnt, big, low12))
    count, la, ha, largest = table_a[TOP][:4]
    lb, hb = table_b[TOP][1:3]
    low, high = min(la, lb), max(ha, hb)
    print('x = %d: count %d, largest %d' % (TOP, count, largest))
    print('table A: %s <= S(x) <= %s' % (outward(la, 22, False),
                                         outward(ha, 22, True)))
    print('table B: %s <= S(x) <= %s' % (outward(lb, 22, False),
                                         outward(hb, 22, True)))
    print('hull: %s <= S(x) <= %s' % (outward(low, 22, False),
                                      outward(high, 22, True)))
    for line in bad:
        print('FAIL', line)
    print('TABLES CHECK: %s' % ('PASS' if not bad else 'FAIL'))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
