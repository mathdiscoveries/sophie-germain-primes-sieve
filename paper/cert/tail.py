#!/usr/bin/env python3
"""Upper bounds for the tail of the sum of reciprocals of Sophie Germain
primes beyond x0 = 10^14, with directed rounding throughout.

Usage: tail.py [-a TABLE_A] [-b TABLE_B] [-g STEP] [-s SMAX] [-q] [-j JOBS]
               [-h]
  -a, --table-a TABLE_A  sieve A's table (count and S(x0) enclosure)
  -b, --table-b TABLE_B  sieve B's table (S(x0) enclosure)
  -g, --grid STEP        relative step of the geometric grid (default
                         1e-4)
  -s, --smax SMAX        log t where the grid stops and the closed form
                         takes over (default 80)
  -q, --quick            skip the grid sums (absorption check, the closed
                         forms and the known answer only)
  -j, --jobs JOBS        worker processes for the grid sums (default 1;
                         the result does not depend on it)

Notation. pi(x) counts the primes p <= x with 2p + 1 prime, S(x) is the
sum of 1/p over them, S its limit, N(t) = pi(t) - pi(x0).  Partial
summation gives S - S(x0) = int_{x0}^inf N(t) t^-2 dt, since N(t) = o(t).

Inputs.  (i) Riesel and Vaughan's inequality (3.20) (Ark. Mat. 21, 1983,
p. 55; Wagstaff 2021, Theorem 2), for (a, b) = (2, 1): for x >= e^L,
every interval of length x holds fewer than 16 c2 x / (log x (B + log x))
+ 2 x^(1/2) primes p with 2p + 1 prime; B = B(L) is their table on p. 54.
(For a general coprime pair with ab even, the whole right-hand side is
multiplied by prod (p - 1)/(p - 2) over the odd primes p dividing ab;
for (2, 1) the product is empty.)
(ii) Wagstaff's Table 5, D = D(L).  Check A below proves, for every row,
that 16 c2 x/(log x (B + log x)) + 2 x^(1/2) <= 16 c2 x/(log x (D + log
x)) for all x >= e^L, so the count in any interval of length x >= e^L is
below U_L(x) = 16 c2 x / (log x (D(L) + log x)) (Wagstaff 2021, Theorem
3).

Bounds on N(t), each valid at every t > x0:
  direct    N(t) <= U_L(t) - pi(x0), L the largest key <= log t;
  interval  N(t) <= U_L(t - x0 + 1) when t - x0 + 1 >= e^24 (the
            integers of (x0, t] lie in an interval of length t - x0 + 1),
            else N(t) <= (t - x0 + 1)/2 + 1 (the odd integers there).
Upper sum.  On each piece [a, b] of the grid N(t) <= N(b); each bound is
evaluated at b with the key taken from a (a lower key gives a smaller D
and a larger, still valid bound), and int_a^b t^-2 dt = 1/a - 1/b.  The
grid is x0 + y for y = 1, (1 + h), (1 + h)^2, ... below x0, then t = 2 x0
(1 + h)^k up to e^SMAX; beyond that the direct bound is integrated in
closed form: sum over Table 5 segments of 16 c2 / D log(hi (lo + D) / (lo
(hi + D))) in s = log t, minus pi(x0)/T.

Conditional bound (hypothesis H, stated in the paper): Platt and
Trudgian's inequality (their Lemma 2, for twin primes) assumed for the
count of p with 2p + 1 prime in every interval of length x >= e^24, with
F(x) = A6 + A7/log x - A8/(x^(1/5) log x) - A9/(x^(1/2) log x),
A6 = 8.72606, A7 = -8.13199, A8 = 22267.55, A9 = 27.6336:
    count < 16 c2 x / (log x (F(x) + log x)) + 2 x^(1/2).
F increases with x, so F at a piece's left end is a valid lower value.
Under H each piece takes the least of the four bounds; beyond e^SMAX the
smaller of the two closed forms (the second adds 4 T^(-1/2)).

Rounding.  Python's decimal module at 50 digits: ln, exp and sqrt are
correctly rounded (to nearest), and each such result is moved one unit
in the last place outward; every other operation is rounded in the
direction that makes the final value an upper bound (or, for the lower
end, a lower bound).  c2 is rounded up at the 20th place from OEIS
A005597 (0.66016181584686957392781211...).

Known answer.  With Wagstaff's inputs at 10^13 (Table 1's S(10^13) plus
half a unit of its 9th place, Table 2's count) the direct closed form
must give an upper end at most his printed 1.8026367 and within 10^-6 of
it.  False variant: D taken from the key above, which must miss that
band.  Exit 0 when every check passes and every bound was computed.
"""

# Standard Library
import argparse
import decimal
import multiprocessing
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# First Party
import tables  # noqa: E402

D = decimal.Decimal
PREC = 50
UP = decimal.Context(prec=PREC, rounding=decimal.ROUND_CEILING)
DN = decimal.Context(prec=PREC, rounding=decimal.ROUND_FLOOR)
NEAR = decimal.Context(prec=PREC, rounding=decimal.ROUND_HALF_EVEN)
decimal.getcontext().prec = PREC

C2_UP = D('0.66016181584686957393')
C2_DN = D('0.66016181584686957392')
X0 = 10 ** 14
# key L: (B(L) of Riesel and Vaughan p. 54, D(L) of Wagstaff's Table 5)
ROWS = {24: ('0.97', '0.95'), 25: ('2.31', '2.296'), 26: ('3.40', '3.39'),
        27: ('4.28', '4.27'), 28: ('5.00', '4.99'), 29: ('5.58', '5.57'),
        31: ('6.45', '6.44'), 34: ('7.24', '7.23'), 36: ('7.56', '7.55'),
        42: ('8.04', '8.03'), 44: ('8.11', '8.10'), 48: ('8.2054', '8.20'),
        60: ('8.302', '8.30'), 82: ('8.3503', '8.35'),
        100: ('8.3708', '8.37'), 127: ('8.3905', '8.39'),
        147: ('8.4004', '8.40'), 174: ('8.4102', '8.41'),
        214: ('8.4201', '8.42'), 278: ('8.4301', '8.43'),
        396: ('8.44004', '8.44'), 690: ('8.45001', '8.45')}
KEYS = sorted(ROWS)
DV = {k: D(ROWS[k][1]) for k in KEYS}
A6, A7, A8, A9 = D('8.72606'), D('-8.13199'), D('22267.55'), D('27.6336')
# Wagstaff 2021: Table 1 at 10^13 plus half a unit, Table 2, Theorem 4.
KNOWN = (10 ** 13, D('1.4898357935'), 15462601989, D('1.8026367'))


def ln_dn(x):
    return NEAR.ln(D(x)).next_minus(DN)


def ln_up(x):
    return NEAR.ln(D(x)).next_plus(UP)


def exp_dn(x):
    return NEAR.exp(D(x)).next_minus(DN)


def sqrt_up(x):
    return NEAR.sqrt(D(x)).next_plus(UP)


def key_at(s_low):
    """The largest key L <= s_low (s_low a lower value of log t)."""
    out = None
    for k in KEYS:
        if k <= s_low:
            out = k
    return out


def check_absorption():
    """[(L, margin)]: 2 L (B + L)(D + L) < 16 c2 (B - D) e^(L/2)."""
    out = []
    for k in KEYS:
        b, d = D(ROWS[k][0]), D(ROWS[k][1])
        left = UP.multiply(UP.multiply(2 * k, b + k), d + k)
        right = DN.multiply(DN.multiply(DN.multiply(16, C2_DN), b - d),
                            exp_dn(D(k) / 2))
        out.append((k, DN.divide(right, left)))
    return out


def u_up(x, s_low, d):
    """16 c2 x / (s (d + s)) rounded up, s >= s_low > 0."""
    den = DN.multiply(s_low, DN.add(d, s_low))
    return UP.divide(UP.multiply(UP.multiply(16, C2_UP), D(x)), den)


def f_low(s_low):
    """A lower value of F at log x >= s_low (F increases with x)."""
    out = DN.add(A6, DN.divide(A7, s_low))
    out = DN.subtract(out, UP.divide(A8, DN.multiply(
        exp_dn(DN.divide(s_low, 5)), s_low)))
    out = DN.subtract(out, UP.divide(A9, DN.multiply(
        exp_dn(DN.divide(s_low, 2)), s_low)))
    return out


def pt_up(x, s_low, f):
    """16 c2 x / (s (f + s)) + 2 sqrt(x) rounded up (f > 0)."""
    return UP.add(u_up(x, s_low, f), UP.multiply(2, sqrt_up(x)))


def closed_direct(s0):
    """16 c2 int_{s0}^inf ds / (s (s + D)) over Table 5's segments."""
    cuts = [s0] + [D(k) for k in KEYS if k > s0] + [None]
    total = D(0)
    for lo, hi in zip(cuts, cuts[1:]):
        d = DV[key_at(lo)]
        if hi is None:
            ratio = UP.divide(UP.add(lo, d), lo)
        else:
            ratio = UP.divide(UP.multiply(hi, UP.add(lo, d)),
                              DN.multiply(lo, DN.add(hi, d)))
        part = UP.multiply(UP.divide(UP.multiply(16, C2_UP), d),
                           ln_up(ratio))
        total = UP.add(total, part)
    return total


def closed_direct_wrong(s0):
    """The false variant: D from the smallest key >= lo."""
    cuts = [s0] + [D(k) for k in KEYS if k > s0] + [None]
    total = D(0)
    for lo, hi in zip(cuts, cuts[1:]):
        above = [k for k in KEYS if k >= lo]
        d = DV[above[0] if above else KEYS[-1]]
        if hi is None:
            ratio = UP.divide(UP.add(lo, d), lo)
        else:
            ratio = UP.divide(UP.multiply(hi, UP.add(lo, d)),
                              DN.multiply(lo, DN.add(hi, d)))
        total = UP.add(total, UP.multiply(
            UP.divide(UP.multiply(16, C2_UP), d), ln_up(ratio)))
    return total


def pt_steps(s0):
    """Cut points in s from s0: steps 0.01 to 100, 0.1 to 300, 1 to 2000."""
    out, s = [s0], s0
    for end, step in ((100, D('0.01')), (300, D('0.1')), (2000, D(1))):
        while s + step <= end:
            s = UP.add(s, step)
            out.append(s)
    return out


def closed_pt(s0):
    """16 c2 int_{s0}^inf ds/(s (s + F)) + 4 e^(-s0/2), F stepwise."""
    total = D(0)
    sixteen = UP.multiply(16, C2_UP)
    cuts = pt_steps(s0) + [None]
    for lo, hi in zip(cuts, cuts[1:]):
        f = f_low(lo)
        if f <= 0:
            raise ValueError('F not positive at %s' % lo)
        if hi is None:
            ratio = UP.divide(UP.add(lo, f), lo)
        else:
            ratio = UP.divide(UP.multiply(hi, UP.add(lo, f)),
                              DN.multiply(lo, DN.add(hi, f)))
        total = UP.add(total, UP.multiply(UP.divide(sixteen, f),
                                          ln_up(ratio)))
    root = UP.divide(4, exp_dn(DN.divide(s0, 2)))
    return UP.add(total, root)


def grid(x0, step, smax):
    """Grid points after x0, as exact decimals (any increasing grid)."""
    ratio = D(1) + D(step)
    y = D(1)
    while y < x0:
        yield DN.add(D(x0), y)
        y = DN.multiply(y, ratio)
    t = D(2 * x0)
    limit = exp_dn(smax)
    while t < limit:
        yield t
        t = DN.multiply(t, ratio)


CHUNKS = 32


def piece_sums(args):
    """Upper sums over the pieces [points[i], points[i + 1]] of a chunk."""
    points, x0, count = args
    sums = {'direct': D(0), 'shift': D(0), 'stacked': D(0)}
    a = points[0]
    s_a = ln_dn(a)
    for b in points[1:]:
        s_b = ln_dn(b)
        weight = UP.subtract(UP.divide(1, a), DN.divide(1, b))
        direct = UP.subtract(u_up(b, s_b, DV[key_at(s_a)]), count)
        y_a = DN.add(DN.subtract(a, x0), 1)
        y_b = UP.add(UP.subtract(b, x0), 1)
        sy_a = ln_dn(y_a)
        if sy_a >= KEYS[0]:
            sy_b = ln_dn(y_b)
            interval = u_up(y_b, sy_b, DV[key_at(sy_a)])
        else:
            interval = UP.add(UP.divide(y_b, 2), 1)
        f_a = f_low(s_a)
        pt_direct = UP.subtract(pt_up(b, s_b, f_a), count)
        if sy_a >= KEYS[0]:
            pt_interval = pt_up(y_b, sy_b, f_low(sy_a))
        else:
            pt_interval = interval
        values = {'direct': direct,
                  'shift': min(direct, interval),
                  'stacked': min(direct, interval, pt_direct,
                                 pt_interval)}
        for name, g in values.items():
            if g > 0:
                sums[name] = UP.add(sums[name], UP.multiply(g, weight))
        a, s_a = b, s_b
    return sums


def grid_sums(x0, count, step, smax, jobs):
    """(sums, last point, pieces): upper sums of the tail over the grid.

    The grid is cut into CHUNKS runs of consecutive pieces (a fixed number,
    so the result does not depend on the number of worker processes); each
    run is summed with upward rounding and the run sums are added upward.
    """
    points = [D(x0)] + list(grid(x0, step, smax))
    size = -(-(len(points) - 1) // CHUNKS)
    tasks = [(points[i:i + size + 1], x0, count)
             for i in range(0, len(points) - 1, size)]
    if jobs > 1:
        with multiprocessing.Pool(jobs) as pool:
            parts = pool.map(piece_sums, tasks)
    else:
        parts = [piece_sums(t) for t in tasks]
    sums = {'direct': D(0), 'shift': D(0), 'stacked': D(0)}
    for part in parts:
        for name in sums:
            sums[name] = UP.add(sums[name], part[name])
    return sums, points[-1], len(points) - 1


def rounded(value, places, up):
    q = D(1).scaleb(-places)
    mode = decimal.ROUND_CEILING if up else decimal.ROUND_FLOOR
    return value.quantize(q, rounding=mode)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-a', '--table-a',
                    default=os.path.join(tables.DATA, 'sieve-a-results.tsv'),
                    help="sieve A's table")
    ap.add_argument('-b', '--table-b',
                    default=os.path.join(tables.DATA, 'sieve-b-results.tsv'),
                    help="sieve B's table")
    ap.add_argument('-g', '--grid', default='1e-4',
                    help='relative grid step (default 1e-4)')
    ap.add_argument('-s', '--smax', type=int, default=80,
                    help='log t where the grid stops (default 80)')
    ap.add_argument('-q', '--quick', action='store_true',
                    help='skip the grid sums')
    ap.add_argument('-j', '--jobs', type=int, default=1,
                    help='worker processes for the grid sums (default 1; '
                         'the result does not depend on it)')
    args = ap.parse_args(argv)
    ok = True
    margins = check_absorption()
    worst = min(m for _, m in margins)
    ok = ok and worst > 1
    print('check A (absorption): %d rows, least ratio right/left %s: %s'
          % (len(margins), rounded(worst, 4, False),
             'holds' if worst > 1 else 'FAILS'))
    x_k, s_k, c_k, printed = KNOWN
    got = UP.subtract(UP.add(s_k, closed_direct(ln_dn(x_k))),
                      DN.divide(c_k, x_k))
    good = got <= printed and printed - got < D('1e-6')
    ok = ok and good
    print('known answer at 10^13: upper %s against the printed %s: %s'
          % (rounded(got, 9, True), printed,
             'passes' if good else 'FAILS'))
    bad = UP.subtract(UP.add(s_k, closed_direct_wrong(ln_dn(x_k))),
                      DN.divide(c_k, x_k))
    bad_ok = bad <= printed and printed - bad < D('1e-6')
    ok = ok and not bad_ok
    print('false variant (D from the key above): upper %s: %s'
          % (rounded(bad, 9, True),
             'fails, as it must' if not bad_ok else 'PASSES (bad)'))
    table_a = tables.read_table(args.table_a, 'a')
    table_b = tables.read_table(args.table_b, 'b')
    count = table_a[X0][0]
    hull_high = max(table_a[X0][2], table_b[X0][2])
    s_high = UP.divide(D(hull_high.numerator), D(hull_high.denominator))
    s_low = DN.divide(D(min(table_a[X0][1], table_b[X0][1]).numerator),
                      D(min(table_a[X0][1], table_b[X0][1]).denominator))
    print('x0 = %d, pi(x0) = %d' % (X0, count))
    print('S(x0) in [%s, %s]' % (rounded(s_low, 22, False),
                                 rounded(s_high, 22, True)))
    s0 = ln_dn(X0)
    landed = UP.subtract(closed_direct(s0), DN.divide(count, X0))
    print('tail, direct closed form from x0: %s' % rounded(landed, 10, True))
    print('upper end, direct closed form: %s'
          % rounded(UP.add(s_high, landed), 7, True))
    if args.quick:
        print('TAIL CHECK: %s (quick)' % ('PASS' if ok else 'FAIL'))
        return 0 if ok else 1
    sums, last, pieces = grid_sums(X0, count, args.grid, D(args.smax),
                                      args.jobs)
    s_last = ln_dn(last)
    rest_direct = UP.subtract(closed_direct(s_last), DN.divide(count, last))
    rest_pt = UP.subtract(closed_pt(s_last), DN.divide(count, last))
    rest_best = min(rest_direct, rest_pt)
    tails = {'direct': UP.add(sums['direct'], rest_direct),
             'shift': UP.add(sums['shift'], rest_direct),
             'stacked': UP.add(sums['stacked'], rest_best)}
    print('grid: step %s, %d pieces, closed form from t = %s (log t >= %s)'
          % (args.grid, pieces, rounded(last, 0, False),
             rounded(s_last, 4, False)))
    grid_ok = tails['direct'] >= landed
    ok = ok and grid_ok
    print('grid check: direct upper sum %s >= closed form %s: %s'
          % (rounded(tails['direct'], 10, True), rounded(landed, 10, True),
             'holds' if grid_ok else 'FAILS'))
    for name, label in (('shift', 'unconditional (direct and interval)'),
                        ('stacked', 'under hypothesis H')):
        end = UP.add(s_high, tails[name])
        print('%s: tail <= %s; S < %s (7 places), S < %s (4 places)'
              % (label, rounded(tails[name], 10, True), rounded(end, 7, True),
                 rounded(end, 4, True)))
    print('lower end: S > %s (7 places), S > %s (4 places)'
          % (rounded(s_low, 7, False), rounded(s_low, 4, False)))
    print('TAIL CHECK: %s' % ('PASS' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
