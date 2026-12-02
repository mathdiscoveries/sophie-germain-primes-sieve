#!/usr/bin/env python3
"""Generate the Abel-piece certificates checked by SophieGermainBrun/TailCert*.lean.

Usage: gen_tail_cert.py [-c CASE] [-o OUTFILE] [-w WIDTH] [-h]
  -c, --case CASE        'shift' (Riesel-Vaughan rows only) or 'stack' (rows and
                         hypothesis H); default 'shift'
  -o, --outfile OUTFILE  the Lean data file to write (default: print summary only)
  -w, --width WIDTH      base piece width in log y (default 0.2 shift, 0.02 stack)

Every number the Lean checker recomputes is recomputed here with exact
fractions, mirroring the definitions in TailCert.lean term for term, so the
predicted total printed here is the total the kernel will compute.  Nothing
here is trusted by Lean: the kernel re-checks every inequality.
"""
# Standard Library
import argparse
import math
from fractions import Fraction as Q

X0 = 10 ** 14
C2UP = Q(66016181584686957393, 10 ** 20)
CRV = 16 * C2UP
L2LO = Q(6931471803, 10 ** 10)
RV_ROWS = [(24, '0.97'), (25, '2.31'), (26, '3.40'), (27, '4.28'), (28, '5.00'),
           (29, '5.58'), (31, '6.45'), (34, '7.24'), (36, '7.56'), (42, '8.04'),
           (44, '8.11'), (48, '8.2054'), (60, '8.302'), (82, '8.3503'),
           (100, '8.3708'), (127, '8.3905'), (147, '8.4004'), (174, '8.4102'),
           (214, '8.4201'), (278, '8.4301'), (396, '8.44004'), (690, '8.45001')]
RV = [(L, Q(B)) for L, B in RV_ROWS]
A6, A7, A8, A9 = Q('8.72606'), Q('-8.13199'), Q('22267.55'), Q('27.6336')
U_DEN = 2 ** 30
P5_DEN = 2 ** 20
LAM_DEN = 10 ** 15
B_DEN = 10 ** 12
V_DEN = 2 ** 40
PV_DEN = 10 ** 25


def log_ser(u, n):
    out = Q(0)
    for i in range(n):
        t = u ** (i + 1) / (i + 1)
        out += t if i % 2 == 0 else -t
    return out


def log_lo(u):
    return log_ser(u, 8) - u ** 9 / (1 - u)


def log_up(u):
    return log_ser(u, 20) + u ** 21 / (1 - u)


def flr(q, d):
    return Q(math.floor(q * d), d)


def cil(q, d):
    return Q(math.ceil(q * d), d)


def l3lo():
    """2 * L2LO + (lower bound of log(3/4) by 20 terms of the series)."""
    x = Q(1, 4)
    s = sum(x ** (i + 1) / (i + 1) for i in range(20))
    return flr(2 * L2LO - s - x ** 21 / (1 - x), 10 ** 15)


L3LO = l3lo()


def smooth_cert(v):
    """(alpha, beta, un): largest 3-smooth s <= v, un/2^30 <= v/s - 1 < 1/8."""
    best = None
    a = 0
    while 2 ** a <= v:
        p = 2 ** a
        b = int(math.floor(math.log(v / p, 3))) + 1
        while p * 3 ** b > v:
            b -= 1
        s = p * 3 ** b
        if best is None or s > best[0]:
            best = (s, a, b)
        a += 1
    s, a, b = best
    un = (v - s) * U_DEN // s
    assert un < 2 ** 27, (v, s)
    return a, b, un


def smooth_log_lo(a, b, un):
    return a * L2LO + b * L3LO + log_lo(Q(un, U_DEN))


def ahat(s, B):
    q = s * (s + B)
    return 1 / q - (2 * s + B) / q ** 2


def khat(s, B):
    q = s * (s + B)
    return (2 * s + B) / q ** 2


def flo_q(s, lam, p5, p2):
    """Mirror of `TailCert.FloQ s lam p5 p2`."""
    return A6 + A7 / s - A8 / (Q(p5, P5_DEN) * lam) - A9 / (p2 * lam)


def iroot(n, k):
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def ceil_exp(s, margin=Q(1, 10 ** 7)):
    """An integer just above e^s (1 + margin): a grid point inside row s."""
    import mpmath
    mpmath.mp.dps = 60
    sv = mpmath.mpf(s.numerator) / s.denominator if isinstance(s, Q) else mpmath.mpf(s)
    mg = mpmath.mpf(margin.numerator) / margin.denominator
    return int(mpmath.ceil(mpmath.e ** sv * (1 + mg)))


def grid(sig0, sig1, wfun):
    keys = [L for L, _ in RV if sig0 < L < sig1]
    pts, s = [Q(sig0)], Q(sig0)
    while s < sig1:
        s2 = min(s + Q(wfun(float(s))).limit_denominator(10 ** 6), Q(sig1))
        nk = [Q(k) for k in keys if s < k < s2]
        if nk:
            s2 = nk[0]
        pts.append(s2)
        s = s2
    ys = [ceil_exp(p) for p in pts]
    out = [ys[0]]
    for y in ys[1:]:
        if y > out[-1]:
            out.append(y)
    return out


def piece(ya, yb, stacked):
    """One certified piece over y in [ya, yb); returns (fields, pv)."""
    if ya == 0:
        fields = dict(ya=0, mode=0, row=0, aa=0, ba=0, ua=0, lama=0, m=0,
                      am=0, bm=0, um=0, lamm=0, r=0, p5=0, p2=0, bn=0)
        ap, kp = Q(1), Q(0)
    else:
        aa, ba, ua = smooth_cert(ya)
        lama = math.floor(smooth_log_lo(aa, ba, ua) * LAM_DEN)
        lam = Q(lama, LAM_DEN)
        row = max(i for i, (L, _) in enumerate(RV) if L <= lam)
        B = RV[row][1]
        mode, p5, p2, bn = 1, 0, 0, 0
        if stacked and lam >= 24:
            p5c = iroot(ya * P5_DEN ** 5, 5)
            p2c = math.isqrt(ya)
            bnc = math.floor(flo_q(lam, lam, p5c, p2c) * B_DEN)
            if Q(bnc, B_DEN) > B and bnc <= 9 * B_DEN:
                mode, p5, p2, bn = 2, p5c, p2c, bnc
                B = Q(bn, B_DEN)
        m = math.isqrt(ya * yb)
        am, bm, um = smooth_cert(m)
        lamm = math.floor(smooth_log_lo(am, bm, um) * LAM_DEN)
        sm = Q(lamm, LAM_DEN)
        assert sm >= 24
        r = max(1, math.isqrt(m))
        ap = CRV * ahat(sm, B) + Q(1, r)
        kp = CRV * m * khat(sm, B) + r
        assert ap >= 0
        fields = dict(ya=ya, mode=mode, row=row, aa=aa, ba=ba, ua=ua,
                      lama=lama, m=m, am=am, bm=bm, um=um, lamm=lamm, r=r,
                      p5=p5, p2=p2, bn=bn)
    a, b = X0 + ya, X0 + yb
    v = cil(Q(yb - ya, a), V_DEN)
    assert v < Q(1, 4)
    pv = cil((kp - ap * X0) * (Q(1, a) - Q(1, b)) + ap * log_up(v), PV_DEN)
    return fields, pv


def tangent_ok(f, stacked):
    """Mirror of `TailCert.tangentOK` (side conditions of modes 1 and 2)."""
    def smooth_ok(v, a, b, un):
        s = 2 ** a * 3 ** b
        return s <= v and un * s <= (v - s) * U_DEN and un < 2 ** 27
    lam, sm = Q(f['lama'], LAM_DEN), Q(f['lamm'], LAM_DEN)
    ok = (smooth_ok(f['ya'], f['aa'], f['ba'], f['ua'])
          and lam <= smooth_log_lo(f['aa'], f['ba'], f['ua'])
          and smooth_ok(f['m'], f['am'], f['bm'], f['um'])
          and sm <= smooth_log_lo(f['am'], f['bm'], f['um'])
          and 24 <= sm and 1 <= f['r'] and 24 <= lam)
    if f['mode'] == 1:
        ok = ok and f['row'] < len(RV) and RV[f['row']][0] <= lam
    elif f['mode'] == 2:
        ok = (ok and stacked and 24 <= lam and 0 < f['p5']
              and f['p5'] ** 5 <= f['ya'] * 2 ** 100 and 0 < f['p2']
              and f['p2'] ** 2 <= f['ya']
              and Q(f['bn'], B_DEN) <= flo_q(lam, lam, f['p5'], f['p2'])
              and f['bn'] <= 9 * B_DEN)
    else:
        ok = False
    return ok


def check_pieces(pieces, yend, stacked):
    """Mirror of `TailCert.checkPieces`; raises on the first bad piece."""
    ends = [f['ya'] for f in pieces[1:]] + [yend]
    for f, yb in zip(pieces, ends):
        ya = f['ya']
        assert ya < yb, ('empty piece', ya, yb)
        assert cil(Q(yb - ya, X0 + ya), V_DEN) < Q(1, 4), ('wide piece', ya)
        if f['mode'] == 0:
            assert ya == 0, ('trivial piece off origin', ya)
        else:
            assert tangent_ok(f, stacked), ('side condition', f)


EPS10 = Q(1, 10 ** 10)
E_LO = Q(27182818283, 10 ** 10)


def exp_lo(s):
    n = math.floor(s)
    return E_LO ** n * (1 + (s - n))


def seg_u(lo, D, s):
    return (s + EPS10) * (lo + D) / (lo * (s + EPS10 + D)) - 1


def tail_u(lo, D):
    return (lo + D) / lo - 1


def rv_tail(C, lo, D, segs):
    """Mirror of `TailCert.rvTailQ` and `rvTailOK` (raises on a failed check)."""
    tot = Q(0)
    for s, D2 in segs:
        u = seg_u(lo, D, s)
        assert lo >= 24 and D > 0 and lo <= s and 0 <= u < Q(1, 4), (lo, D, s)
        tot += C / D * log_up(u)
        lo, D = s, D2
    u = tail_u(lo, D)
    assert lo >= 24 and D > 0 and 0 <= u < Q(1, 4), (lo, D)
    return tot + C / D * log_up(u)


def first_ok(T, segs):
    return not segs or (segs[0][0] >= 0 and T <= exp_lo(segs[0][0]))


def region_rv(T):
    """Region III from T with Riesel-Vaughan rows: (fields, value)."""
    a, b, un = smooth_cert(T)
    lama = math.floor(smooth_log_lo(a, b, un) * LAM_DEN)
    lam = Q(lama, LAM_DEN)
    i0 = max(i for i, (L, _) in enumerate(RV) if L <= lam)
    segs = [(Q(L), B) for L, B in RV[i0 + 1:]]
    rT = math.isqrt(T)
    assert first_ok(T, segs)
    val = rv_tail(CRV, lam, RV[i0][1], segs) + Q(4, rT)
    return dict(T=T, aT=a, bT=b, uT=un, lama=lama, i0=i0, rT=rT), val


def region_h(T, ratio=Q(101, 100), smax=2000):
    """Region III from T under hypothesis H: (fields, value)."""
    a, b, un = smooth_cert(T)
    lama = math.floor(smooth_log_lo(a, b, un) * LAM_DEN)
    lam = Q(lama, LAM_DEN)
    p5 = iroot(T * P5_DEN ** 5, 5)
    p2 = math.isqrt(T)
    ss = []
    sv = Q(math.ceil(lam * ratio * 1000), 1000)
    while sv < smax:
        ss.append(sv)
        sv = Q(math.ceil(sv * ratio * 1000), 1000)
    segs = [(x, flo_q(x, lam, p5, p2)) for x in ss]
    rT = math.isqrt(T)
    assert first_ok(T, segs)
    val = rv_tail(CRV, lam, flo_q(lam, lam, p5, p2), segs) + Q(4, rT)
    return dict(T=T, aT=a, bT=b, uT=un, lama=lama, p5=p5, p2=p2, rT=rT, ss=ss), val


FIELD_ORDER = ['ya', 'mode', 'row', 'aa', 'ba', 'ua', 'lama', 'm', 'am', 'bm',
               'um', 'lamm', 'r', 'p5', 'p2', 'bn']


def build(case, width):
    stacked = case == 'stack'
    if stacked:
        def wf(s):
            if s < 26:
                return 4 * width
            if s < 42:
                return width
            if s < 50:
                return 2 * width
            if s < 60:
                return 5 * width
            return 10 * width
        ys = grid(24, 80, wf)
    else:
        ys = grid(24, 44, lambda s: width)
    ys = [0] + ys
    pieces, total = [], Q(0)
    for ya, yb in zip(ys, ys[1:]):
        f, pv = piece(ya, yb, stacked)
        pieces.append(f)
        total += pv
    check_pieces(pieces, ys[-1], stacked)
    return pieces, ys[-1], total


def lean_q(q):
    return '(%d : ℚ)' % q.numerator if q.denominator == 1 else '%d / %d' % (q.numerator, q.denominator)


def region_lines(name, case, reg):
    if case == 'stack':
        # The segment list is split into typed chunks: one long list literal
        # inside the anonymous constructor times out the elaborator.
        ss = [('(%d / %d : ℚ)' % (x.numerator, x.denominator)) for x in reg['ss']]
        chunk = 80
        names, out = [], []
        for i in range(0, len(ss), chunk):
            nm = 'reg%sSs%d' % (name, i // chunk)
            names.append(nm)
            out += ['/-- Region III segment starts, chunk %d. -/' % (i // chunk),
                    'def %s : List ℚ :=' % nm,
                    '  [%s]' % ',\n   '.join(ss[i:i + chunk]), '']
        return out + ['/-- Region III data under hypothesis H (%s). -/' % name,
                      'def reg%s : HRegion :=' % name,
                      '  ⟨%d, %d, %d, %d, %d, %d, %d, %d,' % tuple(
                          reg[k] for k in ['T', 'aT', 'bT', 'uT', 'lama', 'p5', 'p2', 'rT']),
                      '   %s⟩' % ' ++ '.join(names), '']
    return ['/-- Region III data with Riesel–Vaughan rows (%s). -/' % name,
            'def reg%s : RVRegion := ⟨%d, %d, %d, %d, %d, %d, %d⟩' % ((name,) + tuple(
                reg[k] for k in ['T', 'aT', 'bT', 'uT', 'lama', 'i0', 'rT'])), '']


def write_lean(path, case, pieces, yend, total):
    name = 'Shift' if case == 'shift' else 'Stack'
    chunk = 150
    out = ['module', '', '/-',
           'Copyright (c) 2026 Tyler B. Hughes. All rights reserved.',
           'Released under the Apache 2.0 license.',
           'Authors: Tyler B. Hughes', '-/', '',
           'public import SophieGermainBrun.TailCert', '',
           '/-!', '# Abel-piece certificate data (%s case)' % case, '',
           'Generated by `tools/gen_tail_cert.py -c %s`; every entry is re-checked '
           'by the kernel' % case,
           'through `TailCert.checkPieces`. %d pieces.' % len(pieces), '-/', '',
           '@[expose] public section', '', 'namespace SophieGermainBrun.TailCert', '']
    names = []
    for k in range(0, len(pieces), chunk):
        nm = 'pieces%s%d' % (name, k // chunk)
        names.append(nm)
        out.append('/-- Certificate chunk %d. -/' % (k // chunk))
        out.append('def %s : List PieceCert := [' % nm)
        rows = []
        for f in pieces[k:k + chunk]:
            rows.append('  ⟨' + ', '.join(str(f[x]) for x in FIELD_ORDER) + '⟩')
        out.append(',\n'.join(rows))
        out.append(']')
        out.append('')
    out.append('/-- All pieces of the %s case. -/' % case)
    out.append('def pieces%s : List PieceCert := ' % name + ' ++ '.join(names))
    out.append('')
    out.append('/-- End of the last piece (in `y = t - 10^14`). -/')
    out.append('def yEnd%s : ℕ := %d' % (name, yend))
    out.append('')
    out.append('/-- Claimed total (rounded up), numerator over `10^25`. -/')
    out.append('def total%s : ℚ := %d / 10 ^ 25' % (name, total * PV_DEN))
    out.append('')
    if case == 'stack':
        reg, _ = region_h(X0 + yend)
        out += region_lines('Stack', case, reg)
    else:
        reg, _ = region_rv(X0 + yend)
        out += region_lines('Shift', case, reg)
        reg, _ = region_rv(X0)
        out += region_lines('Landed', case, reg)
    out.append('end SophieGermainBrun.TailCert')
    out.append('')
    with open(path, 'w') as fh:
        fh.write('\n'.join(out))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-c', '--case', default='shift', choices=['shift', 'stack'],
                    help="'shift' or 'stack' (default shift)")
    ap.add_argument('-o', '--outfile', help='Lean data file to write')
    ap.add_argument('-w', '--width', type=float,
                    help='base piece width in log y')
    a = ap.parse_args(argv)
    width = a.width or (0.2 if a.case == 'shift' else 0.02)
    pieces, yend, total = build(a.case, width)
    print('case %s: %d pieces, yEnd %d, total %.15f' % (a.case, len(pieces), yend, float(total)))
    count = Q(132822315652)
    if a.case == 'stack':
        reg, val = region_h(X0 + yend)
        print('stacked tail %.10f (target 0.2838126177)' % float(total + val - count / (X0 + yend)))
    else:
        reg, val = region_rv(X0 + yend)
        print('shift tail %.10f (target 0.2855498448)' % float(total + val - count / (X0 + yend)))
        reg, val = region_rv(X0)
        print('landed tail %.10f (target 0.2919024432)' % float(val - count / X0))
    if a.outfile:
        write_lean(a.outfile, a.case, pieces, yend, total)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
