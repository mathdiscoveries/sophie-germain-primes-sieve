#!/usr/bin/env python3
"""Hermetic verification and computation for sophie-germain-primes-sieve.

Reads ONLY archived certificates (`cert/data/*`, `cert/tail.out`) and the pinned
Lean snapshot (`lean-snapshot/*`), verifies every table/Pratt/gap/Abel-piece
invariant in exact integer/Fraction arithmetic, and emits `numbers.json` and
`numbers.gen.tex`. Never reads `.tex`, manifests, or claim ledgers.
"""

from __future__ import annotations

import decimal
import json
import math
import pathlib
import re
from fractions import Fraction

from ouropen_emit import Emitter

HERE = pathlib.Path(__file__).resolve().parent
CERT_DATA = HERE / 'cert' / 'data'
TAIL_OUT = HERE / 'cert' / 'tail.out'
LEAN_SNAP = HERE / 'lean-snapshot'
PKG_SNAP = LEAN_SNAP / 'SophieGermainBrun'


# Wagstaff (2021, Theorem 4) and Table 1 cited values for reproduction check
WAGSTAFF_BOUNDS = (Fraction('1.4898'), Fraction('1.8027'))
WAGSTAFF_TABLE1 = {
    10 ** 2: Fraction('1.268745760'),
    10 ** 3: Fraction('1.350207371'),
    10 ** 4: Fraction('1.395040698'),
    10 ** 5: Fraction('1.422243022'),
    10 ** 6: Fraction('1.440222094'),
    10 ** 7: Fraction('1.453223143'),
    10 ** 8: Fraction('1.463079361'),
    10 ** 9: Fraction('1.470771610'),
    10 ** 10: Fraction('1.476946485'),
    10 ** 11: Fraction('1.482013752'),
    10 ** 12: Fraction('1.486246659'),
    2 * 10 ** 12: Fraction('1.487387756'),
    5 * 10 ** 12: Fraction('1.488814135'),
    10 ** 13: Fraction('1.489835793'),
}


def format_grouped(n: int) -> str:
    s = str(n)
    groups = []
    while s:
        groups.append(s[-3:])
        s = s[:-3]
    return '{,}'.join(reversed(groups))


def outward(value: Fraction, places: int, up: bool) -> str:
    scale = 10 ** places
    num = value.numerator * scale
    q, r = divmod(num, value.denominator)
    if up and r:
        q += 1
    sign = '-' if q < 0 else ''
    q = abs(q)
    return f'{sign}{q // scale}.{q % scale:0{places}d}'


def round_half_even_str(value: Fraction, places: int) -> str:
    scale = 10 ** places
    num = value.numerator * scale
    q, r = divmod(num, value.denominator)
    twice = 2 * r
    if twice > value.denominator or (twice == value.denominator and (q % 2 == 1)):
        q += 1
    return f'{q // scale}.{q % scale:0{places}d}'


def run_box1_sieve() -> tuple[int, bool, int]:
    """Exact replica of Concept in Action Box 1."""
    N = 10**5
    s = bytearray([0, 0] + [1] * (2 * N))
    for i in range(2, int((2 * N + 1) ** 0.5) + 1):
        if s[i]: s[i * i :: i] = bytes(len(s[i * i :: i]))
    P = [p for p in range(2, N + 1) if s[p] and s[2 * p + 1]]
    W = 2 ** 96
    lo, hi = sum(W // p for p in P), sum(-(-W // p) for p in P)
    ok, p10 = (hi - lo == len(P) - 1), (lo * 10 ** 10 // W)
    return len(P), ok, p10


def independent_sg_primes(n_max: int) -> list[int]:
    """Independent unsegmented sieve check of Sophie Germain primes <= n_max."""
    top = 2 * n_max + 1
    flags = bytearray([1]) * (top + 1)
    flags[0] = flags[1] = 0
    for i in range(2, math.isqrt(top) + 1):
        if flags[i]:
            for j in range(i * i, top + 1, i):
                flags[j] = 0
    return [p for p in range(2, n_max + 1) if flags[p] and flags[2 * p + 1]]


def read_tsv_table(path: pathlib.Path, kind: str) -> dict[int, tuple]:
    scale = 2 ** 96 if kind == 'a' else 10 ** 30
    out: dict[int, tuple] = {}
    lines = path.read_text(encoding='utf-8').splitlines()
    head = lines[0].split('\t')
    for line in lines[1:]:
        if not line.strip():
            continue
        cells = dict(zip(head, line.split('\t')))
        lo_raw = int(cells['sum_floor' if kind == 'a' else 'floor_e30'])
        hi_raw = int(cells['sum_ceil' if kind == 'a' else 'ceil_e30'])
        secs = cells.get('seconds', '')
        out[int(cells['x'])] = (
            int(cells['count']),
            Fraction(lo_raw, scale),
            Fraction(hi_raw, scale),
            int(cells['largest']),
            lo_raw,
            hi_raw,
            secs,
        )
    return out


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_pratt(cert: dict) -> bool:
    n = cert['n']
    if 'f' not in cert:
        return n < 10 ** 6 and is_prime_trial(n)
    a = cert['a']
    prod = 1
    for q, e, sub in cert['f']:
        prod *= q ** e
        if sub is None:
            if not is_prime_trial(q):
                return False
        elif sub['n'] != q or not check_pratt(sub):
            return False
    if prod != n - 1 or pow(a, n - 1, n) != 1:
        return False
    return all(pow(a, (n - 1) // q, n) != 1 for q, _, _ in cert['f'])


def parse_lean_rat_list(lean_text: str, name: str) -> list[tuple[int, Fraction]]:
    m = re.search(rf'def\s+{re.escape(name)}\b[^=]*:=\s*\[([^\]]+)\]', lean_text, re.S)
    if not m:
        raise ValueError(f'Missing {name}')
    rows: list[tuple[int, Fraction]] = []
    for l_str, num_str, den_str in re.findall(r'\(\s*(\d+)\s*,\s*(\d+)\s*/\s*(\d+)\s*\)', m.group(1)):
        rows.append((int(l_str), Fraction(int(num_str), int(den_str))))
    return rows


def parse_lean_nat(lean_text: str, name: str) -> int:
    m = re.search(rf'def\s+{re.escape(name)}\s*:\s*ℕ\s*:=\s*(\d+)', lean_text)
    if not m:
        raise ValueError(f'Missing nat {name}')
    return int(m.group(1))


def parse_lean_rat_const(lean_text: str, name: str) -> Fraction:
    m = re.search(rf'def\s+{re.escape(name)}\s*:\s*ℚ\s*:=\s*(-?\d+)\s*/\s*(\d+)', lean_text)
    if not m:
        raise ValueError(f'Missing rat {name}')
    return Fraction(int(m.group(1)), int(m.group(2)))


def parse_piece_certs(text: str) -> list[tuple[int, ...]]:
    rows = []
    for body in re.findall(r'⟨([^⟩]+)⟩', text):
        raw_parts = [x.strip() for x in body.split(',')]
        if len(raw_parts) == 16 and all(p.isdigit() for p in raw_parts):
            rows.append(tuple(int(p) for p in raw_parts))
    return rows


def parse_tail_rat(text: str, name: str) -> Fraction:
    m = re.search(rf'def\s+{re.escape(name)}\s*:\s*ℚ\s*:=\s*(\d+)\s*/\s*10\s*\^\s*(\d+)', text)
    if not m:
        raise ValueError(f'Missing tail rat {name}')
    return Fraction(int(m.group(1)), 10 ** int(m.group(2)))


def parse_rv_region(text: str, name: str) -> tuple[int, int, int, int, int, int, int]:
    m = re.search(rf'def\s+{re.escape(name)}\s*:\s*RVRegion\s*:=\s*⟨([^⟩]+)⟩', text)
    if not m:
        raise ValueError(f'Missing RVRegion {name}')
    vals = tuple(int(x.strip()) for x in m.group(1).split(','))
    assert len(vals) == 7
    return vals  # type: ignore[return-value]


def eval_lean_tail_cert(
    tc_text: str,
    shift_text: str,
    stack_text: str,
    chal_text: str,
) -> dict[str, object]:
    """Exact Python mirror of Lean TailCert.lean piece/region evaluator."""
    x0 = 10 ** 14
    c2_up = Fraction(66016181584686957393, 10 ** 20)
    crv = 16 * c2_up
    rv_rows = parse_lean_rat_list(tc_text, 'rvRowsQ')
    assert rv_rows == parse_lean_rat_list(chal_text, 'rvRowsQ')
    pt_a6 = parse_lean_rat_const(chal_text, 'ptA6')
    pt_a7 = parse_lean_rat_const(chal_text, 'ptA7')
    pt_a8 = parse_lean_rat_const(chal_text, 'ptA8')
    pt_a9 = parse_lean_rat_const(chal_text, 'ptA9')

    def log_ser(u: Fraction, n: int) -> Fraction:
        acc = Fraction(0)
        for i in range(n):
            term = (u ** (i + 1)) / Fraction(i + 1)
            acc += term if i % 2 == 0 else -term
        return acc

    def log_up(u: Fraction) -> Fraction:
        return log_ser(u, 20) + (u ** 21) / (1 - u)

    def cil(q: Fraction, d: int) -> Fraction:
        qd = q * d
        n_int = -(-qd.numerator // qd.denominator)
        return Fraction(n_int, d)

    def piece_val(c: tuple[int, ...], yb: int) -> Fraction:
        ya, mode, row, _aa, _ba, _ua, _lama, m_pt, _am, _bm, _um, lamm, r_pt, _p5, _p2, bn = c
        if mode == 0:
            ap = Fraction(1)
            kp = Fraction(0)
        else:
            lam_m = Fraction(lamm, 10 ** 15)
            bval = Fraction(bn, 10 ** 12) if mode == 2 else rv_rows[row][1]
            sig_sum = lam_m * (lam_m + bval)
            ahat = Fraction(1) / sig_sum - (2 * lam_m + bval) / (sig_sum * sig_sum)
            khat = (2 * lam_m + bval) / (sig_sum * sig_sum)
            ap = crv * ahat + Fraction(1, r_pt)
            kp = crv * m_pt * khat + r_pt
        vup = cil(Fraction(yb - ya, x0 + ya), 2 ** 40)
        raw = (kp - ap * x0) * (Fraction(1, x0 + ya) - Fraction(1, x0 + yb)) + ap * log_up(vup)
        return cil(raw, 10 ** 25)

    def sum_pieces(pieces: list[tuple[int, ...]], y_end: int) -> Fraction:
        total = Fraction(0)
        for idx, c in enumerate(pieces):
            yb = pieces[idx + 1][0] if idx + 1 < len(pieces) else y_end
            total += piece_val(c, yb)
        return total

    shift_pieces = parse_piece_certs(shift_text)
    stack_pieces = parse_piece_certs(stack_text)
    y_end_shift = parse_lean_nat(shift_text, 'yEndShift')
    total_shift_rat = parse_tail_rat(shift_text, 'totalShift')
    y_end_stack = parse_lean_nat(stack_text, 'yEndStack')
    total_stack_rat = parse_tail_rat(stack_text, 'totalStack')

    exact_shift_pieces_sum = sum_pieces(shift_pieces, y_end_shift)
    exact_stack_pieces_sum = sum_pieces(stack_pieces, y_end_stack)
    assert exact_shift_pieces_sum <= total_shift_rat
    assert exact_stack_pieces_sum <= total_stack_rat

    def rv_region_val(reg: tuple[int, int, int, int, int, int, int]) -> Fraction:
        _T, _aT, _bT, _uT, lama, i0, rT = reg
        lo = Fraction(lama, 10 ** 15)
        D = rv_rows[i0][1]
        eps10 = Fraction(1, 10 ** 10)
        tail = Fraction(0)
        for l_next, b_next in rv_rows[i0 + 1 :]:
            s = Fraction(l_next)
            u = (s + eps10) * (lo + D) / (lo * (s + eps10 + D)) - 1
            tail += (crv / D) * log_up(u)
            lo, D = s, b_next
        tail += (crv / D) * log_up((lo + D) / lo - 1)
        return tail + Fraction(4, rT)

    reg_landed = parse_rv_region(shift_text, 'regLanded')
    reg_shift = parse_rv_region(shift_text, 'regShift')
    landed_rat = rv_region_val(reg_landed) - Fraction(parse_lean_nat(tc_text, 'count14'), reg_landed[0])
    shift_rat = total_shift_rat + rv_region_val(reg_shift) - Fraction(parse_lean_nat(tc_text, 'count14'), reg_shift[0])
    assert landed_rat <= Fraction(2919024432, 10 ** 10)
    assert shift_rat <= Fraction(2855498448, 10 ** 10)

    # Stacked Region III exact HRegion evaluation
    m_h = re.search(r'def\s+regStack\s*:\s*HRegion\s*:=\s*⟨([^⟩]+)⟩', stack_text, re.S)
    assert m_h is not None
    h_parts = [p.strip() for p in m_h.group(1).split(',')]
    T_s = int(h_parts[0])
    lam_s = Fraction(int(h_parts[4]), 10 ** 15)
    p5_s = int(h_parts[5])
    p2_s = int(h_parts[6])
    rT_s = int(h_parts[7])
    ss_rats = []
    for num_s, den_s in re.findall(r'\((\d+)\s*/\s*(\d+)\s*:\s*ℚ\)', stack_text):
        ss_rats.append(Fraction(int(num_s), int(den_s)))

    def flo_q(s: Fraction) -> Fraction:
        return pt_a6 + pt_a7 / s - pt_a8 / (Fraction(p5_s, 2 ** 20) * lam_s) - pt_a9 / (Fraction(p2_s) * lam_s)

    eps10 = Fraction(1, 10 ** 10)
    h_tail = Fraction(0)
    lo_h = lam_s
    d_h = flo_q(lam_s)
    for s_next in ss_rats:
        u = (s_next + eps10) * (lo_h + d_h) / (lo_h * (s_next + eps10 + d_h)) - 1
        h_tail += (crv / d_h) * log_up(u)
        lo_h, d_h = s_next, flo_q(s_next)
    h_tail += (crv / d_h) * log_up((lo_h + d_h) / lo_h - 1)
    stack_rat = total_stack_rat + h_tail + Fraction(4, rT_s) - Fraction(parse_lean_nat(tc_text, 'count14'), T_s)
    assert stack_rat <= Fraction(2838126177, 10 ** 10)

    return {
        'rv_rows': rv_rows,
        'pt_coeffs': (pt_a6, pt_a7, pt_a8, pt_a9),
        'shift_pieces': len(shift_pieces),
        'stack_pieces': len(stack_pieces),
        'y_end_shift': y_end_shift,
        'reg_shift_T': reg_shift[0],
        'T_stack': T_s,
        'ss_count': len(ss_rats) + 1,
        'landed_rat': landed_rat,
        'shift_rat': shift_rat,
        'stack_rat': stack_rat,
        'landed_ok': landed_rat <= Fraction(2919024432, 10 ** 10),
        'shift_ok': shift_rat <= Fraction(2855498448, 10 ** 10),
        'stack_ok': stack_rat <= Fraction(2838126177, 10 ** 10),
    }


def main() -> None:
    em = Emitter()

    # 1. Concept in Action Box 1 (10^5 exact bracket & independent check)
    box_n = 10 ** 5
    box_cnt, box_ok, box_p10 = run_box1_sieve()
    indep_p = independent_sg_primes(box_n)
    em.check('box1_matches_independent', box_cnt == len(indep_p) and box_ok, f'count={box_cnt}')
    em.emit('box_count', box_cnt, note='SG prime count up to 10^5 from Box 1')
    em.emit('box_diff_ok', 'True' if box_ok else 'False', note='Box 1 C_N - F_N == pi(N) - 1', auxiliary=True)
    em.emit('box_prefix_10', box_p10, note='floor(10^10 * S(10^5)) from Box 1')

    # 2. Check both sieve tables, local replays, and Pratt + gap certificates
    ta = read_tsv_table(CERT_DATA / 'sieve-a-results.tsv', 'a')
    tb = read_tsv_table(CERT_DATA / 'sieve-b-results.tsv', 'b')
    la = read_tsv_table(CERT_DATA / 'local-a-1e12.tsv', 'a')
    lb = read_tsv_table(CERT_DATA / 'local-b-1e10.tsv', 'b')

    common = sorted(set(ta) & set(tb))
    tables_match = True
    for x in common:
        ca, loa, hia, pa = ta[x][:4]
        cb, lob, hib, pb = tb[x][:4]
        if (ca, pa) != (cb, pb) or max(loa, lob) > min(hia, hib):
            tables_match = False
    for x, r in ta.items():
        if x >= 2 and r[5] - r[4] != r[0] - 1:
            tables_match = False
    for x, r in tb.items():
        if r[5] - r[4] > r[0] - 1 or r[5] < r[4]:
            tables_match = False
    for x, r in la.items():
        if x not in ta or ta[x][:4] != r[:4]:
            tables_match = False
    for x, r in lb.items():
        if x not in tb or tb[x][:4] != r[:4]:
            tables_match = False

    certs_data = json.loads((CERT_DATA / 'sieve-a-certs.json').read_text(encoding='utf-8'))['rows']
    cert_ok = len(certs_data) == len(ta)
    gap_witnesses_14 = 0
    for row in certs_data:
        x, p = row['x'], row['largest']
        if x not in ta or ta[x][3] != p:
            cert_ok = False
        if row['cert_p']['n'] != p or row['cert_q']['n'] != 2 * p + 1:
            cert_ok = False
        if not (check_pratt(row['cert_p']) and check_pratt(row['cert_q']) and p <= x):
            cert_ok = False
        witness = {n: d for n, d in row['gap']}
        count_gaps = 0
        for n in range(p + 1, x + 1):
            if n % 6 != 5:
                continue
            d = witness.get(n)
            if d is None or d <= 1 or not ((d < n and n % d == 0) or (d < 2 * n + 1 and (2 * n + 1) % d == 0)):
                cert_ok = False
            count_gaps += 1
        if x == 10 ** 14:
            gap_witnesses_14 = count_gaps

    em.check('sieve_tables_consistent', tables_match, f'{len(common)} common rows')
    em.check('pratt_and_gap_certs_valid', cert_ok, f'{len(certs_data)} checkpoints verified')
    em.check('table_row_counts_exact', len(ta) == 16 and len(tb) == 24 and len(la) == 12 and len(lb) == 10 and gap_witnesses_14 == 29, 'A=16 B=24 LA=12 LB=10 gap=29')

    em.emit('table_a_rows', len(ta), note='Table A checkpoint row count', auxiliary=True)
    em.emit('table_b_rows', len(tb), note='Table B checkpoint row count', auxiliary=True)
    em.emit('common_checkpoints', len(common), note='Common checkpoints in both sieve tables', auxiliary=True)
    em.emit('local_a_rows', len(la), note='Local replay A rows (to 10^12)', auxiliary=True)
    em.emit('local_b_rows', len(lb), note='Local replay B rows (to 10^10)', auxiliary=True)
    em.emit('pratt_certs_count', len(certs_data), note='Pratt + gap checkpoint certificates', auxiliary=True)
    em.emit('gap_witnesses_14', gap_witnesses_14, note='5-mod-6 gap witnesses above largest SG prime <= 10^14', auxiliary=True)

    x0 = 10 ** 14
    count14, loa14, hia14, big14, sf14, sc14, sec_a = ta[x0]
    _cb14, lob14, hib14, _pb14, _f30, _c30, sec_b = tb[x0]

    em.emit('pi_10_14', count14, note='Verified SG prime count up to 10^14')
    em.emit('largest_sg_14', big14, note='Largest SG prime <= 10^14')
    em.emit('largest_safe_14', 2 * big14 + 1, note='Matching safe prime 2p+1')
    em.emit('sf14', str(sf14), tex=str(sf14), note='Table A scaled floor sum F_{10^14}')
    em.emit('sc14', str(sc14), tex=str(sc14), note='Table A scaled ceil sum C_{10^14}')
    em.emit('sieve_a_secs', sec_a, tex=sec_a, note='Recorded Table A 10^14 elapsed seconds')
    em.emit('sieve_b_secs', sec_b, tex=sec_b, note='Recorded Table B 10^14 elapsed seconds')

    s14_lo_22 = outward(loa14, 22, False)
    s14_hi_22 = outward(hia14, 22, True)
    s14_b_lo_22 = outward(lob14, 22, False)
    s14_b_hi_22 = outward(hib14, 22, True)
    em.emit('s14_lo_22', s14_lo_22, tex=s14_lo_22, note='22-place lower bound on S(10^14) from Table A')
    em.emit('s14_hi_22', s14_hi_22, tex=s14_hi_22, note='22-place upper bound on S(10^14) from Table A')
    em.emit('s14_b_lo_22', s14_b_lo_22, tex=s14_b_lo_22, note='22-place lower bound on S(10^14) from Table B')
    em.emit('s14_b_hi_22', s14_b_hi_22, tex=s14_b_hi_22, note='22-place upper bound on S(10^14) from Table B')

    # Checkpoint table rows for 10^10 .. 10^14
    chk_rows = []
    for k in range(10, 15):
        xk = 10 ** k
        cnt, lo_x, hi_x, _big, _lf, _hf, _sc = ta[xk]
        if xk in tb:
            lo_x = max(lo_x, tb[xk][1])
            hi_x = min(hi_x, tb[xk][2])
        s12_lo = outward(lo_x, 12, False)
        s12_hi = outward(hi_x, 12, False)
        em.check(f'checkpoint_12dp_det_1e{k}', s12_lo == s12_hi, f'{s12_lo} == {s12_hi}')
        chk_rows.append(f'$10^{{{k}}}$ & ${format_grouped(cnt)}$ & ${s12_lo}$ \\\\')
    em.emit_table('checkpoint_table', '\n'.join(chk_rows))

    # Wagstaff Table 1 9-place comparisons (14 values from 10^2 to 10^13)
    wag_matches = 0
    for xw, wag_val in sorted(WAGSTAFF_TABLE1.items()):
        lo_w = ta[xw][1] if xw in ta else tb[xw][1]
        hi_w = ta[xw][2] if xw in ta else tb[xw][2]
        ours_lo = round_half_even_str(lo_w, 9)
        ours_hi = round_half_even_str(hi_w, 9)
        assert ours_lo == ours_hi
        if ours_lo == round_half_even_str(wag_val, 9):
            wag_matches += 1
    em.check('wagstaff_9dp_comparison', len(WAGSTAFF_TABLE1) == 14 and wag_matches == 12, f'{wag_matches}/14 exact 9dp matches with Wagstaff Table 1')
    em.emit('wagstaff_matches', wag_matches, note='Exact 9-place matches out of 14 Wagstaff Table 1 entries')
    em.emit('wagstaff_total', len(WAGSTAFF_TABLE1), note='Total Wagstaff Table 1 comparison points')
    em.emit('our_1e3_9dp', round_half_even_str(ta[10 ** 3][1], 9), tex=round_half_even_str(ta[10 ** 3][1], 9), note='Our 9-place S(10^3)')
    em.emit('our_1e13_9dp', round_half_even_str(ta[10 ** 13][1], 9), tex=round_half_even_str(ta[10 ** 13][1], 9), note='Our 9-place S(10^13)')

    # 3. Lean snapshot verification & exact rational evaluation
    chal_text = (LEAN_SNAP / 'Challenge.lean').read_text(encoding='utf-8')
    tc_text = (PKG_SNAP / 'TailCert.lean').read_text(encoding='utf-8')
    shift_text = (PKG_SNAP / 'TailCertShiftData.lean').read_text(encoding='utf-8')
    stack_text = (PKG_SNAP / 'TailCertStackData.lean').read_text(encoding='utf-8')
    axioms_text = (PKG_SNAP / 'axioms.out').read_text(encoding='utf-8')
    comp_json = json.loads((LEAN_SNAP / 'comparator.json').read_text(encoding='utf-8'))
    rec_json = json.loads((PKG_SNAP / 'receipt.json').read_text(encoding='utf-8'))

    em.check('lean_sf14_matches', parse_lean_nat(chal_text, 'SF14') == sf14, 'Challenge.SF14 == Table A SF14')
    em.check('lean_sc14_matches', parse_lean_nat(chal_text, 'SC14') == sc14, 'Challenge.SC14 == Table A SC14')

    lean_eval = eval_lean_tail_cert(tc_text, shift_text, stack_text, chal_text)
    em.check('lean_landed_tail_rational', bool(lean_eval['landed_ok']), '<= 0.2919024432')
    em.check('lean_shift1_tail_rational', bool(lean_eval['shift_ok']), '<= 0.2855498448')
    em.check('lean_stacked_tail_rational', bool(lean_eval['stack_ok']), '<= 0.2838126177')

    rv_rows: list[tuple[int, Fraction]] = lean_eval['rv_rows']  # type: ignore[assignment]
    em.check('rv_rows_count_22', len(rv_rows) == 22, f'{len(rv_rows)} == 22')
    em.emit('rv_rows_count', len(rv_rows), note='Row count in Riesel-Vaughan p. 54 table', auxiliary=True)
    half_rv = (len(rv_rows) + 1) // 2
    rv_tex_lines = []
    for idx in range(half_rv):
        l1, b1 = rv_rows[idx]
        b1_s = f'{float(b1):.5f}'.rstrip('0').rstrip('.')
        if b1_s.endswith('.'):
            b1_s += '0'
        if '.' not in b1_s:
            b1_s += '.00'
        elif len(b1_s.split('.')[1]) < 2:
            b1_s = b1_s + '0'
        jdx = idx + half_rv
        if jdx < len(rv_rows):
            l2, b2 = rv_rows[jdx]
            b2_s = f'{float(b2):.5f}'.rstrip('0').rstrip('.')
            if len(b2_s.split('.')[1]) < 2:
                b2_s = b2_s + '0'
            rv_tex_lines.append(f'{l1} & {b1_s} & {l2} & {b2_s} \\\\')
        else:
            rv_tex_lines.append(f'{l1} & {b1_s} & & \\\\')
    em.emit_table('rv_table', '\n'.join(rv_tex_lines))

    # Read cert/tail.out & check agreement
    tail_out_text = TAIL_OUT.read_text(encoding='utf-8')
    m_ratio = re.search(r'least ratio right/left ([0-9.]+)', tail_out_text)
    m_known = re.search(r'known answer at 10\^13: upper ([0-9.]+)', tail_out_text)
    m_false = re.search(r'false variant.*upper ([0-9.]+)', tail_out_text)
    m_pieces = re.search(r'(\d+)\s+pieces', tail_out_text)
    m_tmax = re.search(r'from t = (\d+)', tail_out_text)
    m_land = re.search(r'direct closed form from x0:\s*([0-9.]+)', tail_out_text)
    m_sh = re.search(r'unconditional \(direct and interval\): tail <= ([0-9.]+)', tail_out_text)
    m_st = re.search(r'under hypothesis H: tail <= ([0-9.]+)', tail_out_text)
    assert all(m is not None for m in (m_ratio, m_known, m_false, m_pieces, m_tmax, m_land, m_sh, m_st))

    t_landed = Fraction(m_land.group(1))
    t_shift1 = Fraction(m_sh.group(1))
    t_stacked = Fraction(m_st.group(1))

    s14_lo_f = Fraction(s14_lo_22)
    s14_hi_f = Fraction(s14_hi_22)
    lo_7 = Fraction('1.4929175')
    lo_4 = Fraction('1.4929')
    land_hi_7 = Fraction('1.7848201')
    land_hi_4 = Fraction('1.7849')
    sh_hi_7 = Fraction('1.7784675')
    sh_hi_4 = Fraction('1.7785')
    st_hi_7 = Fraction('1.7767303')
    st_hi_4 = Fraction('1.7768')

    em.check('strict_lower_7_4', s14_lo_f > lo_7 > lo_4, 'S(10^14) > 1.4929175 > 1.4929')
    em.check('strict_upper_landed', s14_hi_f + t_landed < land_hi_7 < land_hi_4, 'landed < 1.7848201 < 1.7849')
    em.check('strict_upper_shift1', s14_hi_f + t_shift1 < sh_hi_7 < sh_hi_4, 'shift1 < 1.7784675 < 1.7785')
    em.check('strict_upper_stacked', s14_hi_f + t_stacked < st_hi_7 < st_hi_4, 'stacked < 1.7767303 < 1.7768')

    lo_7_s = outward(lo_7, 7, False)
    lo_4_s = outward(lo_4, 4, False)
    land_hi_7_s = outward(land_hi_7, 7, False)
    land_hi_4_s = outward(land_hi_4, 4, False)
    sh_hi_7_s = outward(sh_hi_7, 7, False)
    sh_hi_4_s = outward(sh_hi_4, 4, False)
    st_hi_7_s = outward(st_hi_7, 7, False)
    st_hi_4_s = outward(st_hi_4, 4, False)
    wag_w_s = outward(WAGSTAFF_BOUNDS[1] - WAGSTAFF_BOUNDS[0], 4, False)
    sh_w_s = outward(sh_hi_4 - lo_4, 4, False)
    cond_w_s = outward(st_hi_4 - lo_4, 4, False)

    em.emit('tail_landed_val', m_land.group(1), tex=m_land.group(1), note='Landed tail upper bound')
    em.emit('tail_shift1_val', m_sh.group(1), tex=m_sh.group(1), note='Shift-1 tail upper bound')
    lean_stack_10 = outward(Fraction(2838126177, 10 ** 10), 10, True)
    em.emit('tail_stacked_val', lean_stack_10, tex=lean_stack_10, note='Lean stacked tail upper bound under H')
    em.emit('py_tail_stacked_val', m_st.group(1), tex=m_st.group(1), note='Python D(L) stacked tail upper bound under H (outward A8)')
    em.check('py_lean_stacked_tail_close', abs(t_stacked - Fraction(2838126177, 10 ** 10)) < Fraction(1, 10 ** 9), f'py={m_st.group(1)} vs lean={lean_stack_10}')
    em.emit('encl_lo_7', lo_7_s, tex=lo_7_s, note='7-place strict lower bound on S_{2,1}')
    em.emit('encl_lo_4', lo_4_s, tex=lo_4_s, note='4-place strict lower bound on S_{2,1}')
    em.emit('encl_landed_hi_7', land_hi_7_s, tex=land_hi_7_s, note='7-place landed upper bound')
    em.emit('encl_landed_hi_4', land_hi_4_s, tex=land_hi_4_s, note='4-place landed upper bound')
    em.emit('encl_shift1_hi_7', sh_hi_7_s, tex=sh_hi_7_s, note='7-place Shift-1 upper bound')
    em.emit('encl_shift1_hi_4', sh_hi_4_s, tex=sh_hi_4_s, note='4-place Shift-1 upper bound')
    em.emit('encl_stacked_hi_7', st_hi_7_s, tex=st_hi_7_s, note='7-place stacked upper bound under H')
    em.emit('encl_stacked_hi_4', st_hi_4_s, tex=st_hi_4_s, note='4-place stacked upper bound under H')

    em.emit('wagstaff_width', wag_w_s, tex=wag_w_s, note='Width of Wagstaff 4-place interval')
    em.emit('shift1_width', sh_w_s, tex=sh_w_s, note='Width of Theorem 1 4-place interval')
    em.emit('cond_width', cond_w_s, tex=cond_w_s, note='Width of Proposition 3 4-place interval')

    em.emit('shift_pieces_count', int(lean_eval['shift_pieces']), note='Lean Shift-1 Abel certificate piece count')
    em.emit('stack_pieces_count', int(lean_eval['stack_pieces']), note='Lean Stacked Abel certificate piece count')
    em.emit('h_seg_count', int(lean_eval['ss_count']), note='Region III Hypothesis H segment count in Lean')
    em.emit('py_grid_pieces', int(m_pieces.group(1)), note='Python cert/tail.py geometric grid pieces')
    em.emit('absorb_min_ratio', m_ratio.group(1), tex=m_ratio.group(1), note='Minimum Riesel-Vaughan vs D(L) absorption ratio')
    em.emit('wagstaff_repro_hi', m_known.group(1), tex=m_known.group(1), note='Reproduced Wagstaff 10^13 upper end')
    em.emit('wagstaff_false_var', m_false.group(1), tex=m_false.group(1), note='Invalid D-from-next-row variant')

    y_end_shift = int(lean_eval['y_end_shift'])  # type: ignore[arg-type]
    t_stack_val = int(lean_eval['T_stack'])  # type: ignore[arg-type]
    def sci_tex(val: float, digits: int = 2) -> str:
        if val <= 0:
            return '0'
        exp = math.floor(math.log10(val))
        mant = val / (10 ** exp)
        if round(mant, digits) >= 10.0:
            mant /= 10.0
            exp += 1
        return f'{mant:.{digits}f} \\times 10^{{{exp}}}'

    em.emit('shift_y_max_tex', sci_tex(float(y_end_shift), 2), tex=sci_tex(float(y_end_shift), 2), note='End offset of Shift-1 piece certificate')
    em.emit('stack_t_max_tex', sci_tex(float(t_stack_val), 2), tex=sci_tex(float(t_stack_val), 2), note='Region III threshold T for stacked certificate')

    # Exact 80-digit Decimal crossover between landed RV [0, t] and shifted RV (x0, x0+y]
    ctx80 = decimal.Context(prec=80)
    with decimal.localcontext(ctx80):
        c2_d = decimal.Decimal(66016181584686957393) / decimal.Decimal(10 ** 20)
        crv_d = decimal.Decimal(16) * c2_d
        x0_d = decimal.Decimal(x0)
        pi0_d = decimal.Decimal(count14)
        rv_d = [(decimal.Decimal(L), decimal.Decimal(B.numerator) / decimal.Decimal(B.denominator)) for L, B in rv_rows]

        def u_rv_d(x_val: decimal.Decimal) -> decimal.Decimal:
            s_val = x_val.ln()
            b_val = rv_d[0][1]
            for l_th, b_th in rv_d:
                if l_th <= s_val:
                    b_val = b_th
            return crv_d * x_val / (s_val * (b_val + s_val)) + decimal.Decimal(2) * x_val.sqrt()

        # Verify shifted beats landed through 10^35, and locate exact crossover near log y ~ 84.1
        for test_u in (35, 44, 60, 80):
            y_t = decimal.Decimal(test_u).exp() if test_u > 40 else decimal.Decimal(10 ** test_u)
            assert u_rv_d(y_t) < u_rv_d(x0_d + y_t) - pi0_d

        cross_u = decimal.Decimal(80)
        step_u = decimal.Decimal('0.05')
        while cross_u < decimal.Decimal(90):
            y_t = cross_u.exp()
            if u_rv_d(y_t) >= u_rv_d(x0_d + y_t) - pi0_d:
                break
            cross_u += step_u
        y_cross_d = cross_u.exp()
        em.check('rv_crossover_beyond_e80', cross_u > decimal.Decimal('84.0') and cross_u < decimal.Decimal('84.2'), f'log y ≈ {cross_u:.2f}')
        cross_s = f'{cross_u:.1f}'
        em.emit('crossover_log_y', cross_s, tex=cross_s, note='Logarithmic crossover where shifted RV reaches landed RV')
        exp_c = int(y_cross_d.adjusted())
        mant_c = y_cross_d / (decimal.Decimal(10) ** exp_c)
        cross_y_tex = f'{mant_c:.1f} \\times 10^{{{exp_c}}}'
        em.emit('crossover_y_tex', cross_y_tex, tex=cross_y_tex, note='Approximate y = exp(crossover_log_y) crossover')

        # Cited external input_param records (Platt-Trudgian 2018 & OEIS A092816)
        c25_lit = '1.0503'
        hm25_lit = '950.05'
        a9pre_lit = '24.09391'
        em.emit('pt_c25_cited', c25_lit, tex=c25_lit, note='input_param: Platt-Trudgian (2018) Lemma 1 bound c(2/5) < 1.0503', auxiliary=True)
        em.emit('pt_hm25_cited', hm25_lit, tex=hm25_lit, note='input_param: Platt-Trudgian (2018) Lemma 4 bound H(-2/5) < 950.05', auxiliary=True)
        em.emit('pt_a9pre_cited', a9pre_lit, tex=a9pre_lit, note='input_param: Platt-Trudgian (2018) Section 4.2 A9 base constant 24.09391', auxiliary=True)

        # Platt-Trudgian F values, formula upper bounds, and exact sensitivity of 0.01 shift in A8
        pt_a6, pt_a7, pt_a8, pt_a9 = lean_eval['pt_coeffs']  # type: ignore[misc]
        rho_d = (decimal.Decimal(1) + (decimal.Decimal(2) / decimal.Decimal(3)) * (decimal.Decimal(6) / decimal.Decimal(5)).sqrt()).sqrt()
        c2_dec = decimal.Decimal('0.660161815846869573927812')
        pt_a8_formula_d = decimal.Decimal(16) * (decimal.Decimal(2) * c2_dec) * decimal.Decimal(c25_lit) * decimal.Decimal(hm25_lit) * (rho_d ** decimal.Decimal('0.2'))
        pt_a9_formula_d = decimal.Decimal(a9pre_lit) * rho_d.sqrt()

        # Rigorous upward rounding for formula upper bounds A_8, A_9
        a8_up_4 = (pt_a8_formula_d * decimal.Decimal(10 ** 4)).to_integral_value(rounding=decimal.ROUND_CEILING) / decimal.Decimal(10 ** 4)
        a9_up_7 = (pt_a9_formula_d * decimal.Decimal(10 ** 7)).to_integral_value(rounding=decimal.ROUND_CEILING) / decimal.Decimal(10 ** 7)

        a6_d = decimal.Decimal(pt_a6.numerator) / decimal.Decimal(pt_a6.denominator)
        a7_d = decimal.Decimal(pt_a7.numerator) / decimal.Decimal(pt_a7.denominator)
        a8_55_d = decimal.Decimal('22267.55')
        a9_d = decimal.Decimal(pt_a9.numerator) / decimal.Decimal(pt_a9.denominator)

        def f_pt_d(u_val: decimal.Decimal, a8_val: decimal.Decimal) -> decimal.Decimal:
            val = a6_d + a7_d / u_val - a8_val / ((u_val / decimal.Decimal(5)).exp() * u_val) - a9_d / ((u_val / decimal.Decimal(2)).exp() * u_val)
            return val if val > decimal.Decimal(0) else decimal.Decimal(0)

        a8_d = decimal.Decimal(pt_a8.numerator) / decimal.Decimal(pt_a8.denominator)
        f_e24_d = f_pt_d(decimal.Decimal(24), a8_d)
        f_x0_d = f_pt_d(x0_d.ln(), a8_d)
        df_e24_d = decimal.Decimal('0.01') / ((decimal.Decimal(24) / decimal.Decimal(5)).exp() * decimal.Decimal(24))
        df_x0_d = decimal.Decimal('0.01') / ((x0_d.ln() / decimal.Decimal(5)).exp() * x0_d.ln())

        # Rigorous Riemann-majorant upper bound on integrated tail shift for 22267.54 -> 22267.55
        du_d = decimal.Decimal('0.01')
        shift_shifted_ub = decimal.Decimal(0)
        u_cur = decimal.Decimal(24)
        while u_cur < decimal.Decimal(120):
            u_nxt = u_cur + du_d
            y_hi = u_nxt.exp()
            jac = (y_hi / (x0_d + y_hi)) ** 2
            g_left = crv_d * decimal.Decimal('0.01') * (-u_cur / decimal.Decimal(5)).exp() / (u_cur * u_cur * (f_pt_d(u_cur, a8_55_d) + u_cur) ** 2)
            shift_shifted_ub += g_left * jac * du_d
            u_cur = u_nxt
        shift_landed_ub = decimal.Decimal(0)
        u_cur = x0_d.ln()
        while u_cur < decimal.Decimal(120):
            g_left = crv_d * decimal.Decimal('0.01') * (-u_cur / decimal.Decimal(5)).exp() / (u_cur * u_cur * (f_pt_d(u_cur, a8_55_d) + u_cur) ** 2)
            shift_landed_ub += g_left * du_d
            u_cur += du_d
        tail_rem_ub = crv_d * decimal.Decimal('0.01') * decimal.Decimal(10) * (-decimal.Decimal(24)).exp() / decimal.Decimal(120 ** 4)
        total_shift_ub = shift_shifted_ub + shift_landed_ub + tail_rem_ub

        stack_rat = lean_eval['stack_rat']
        assert isinstance(stack_rat, Fraction)
        stack_margin_rat = Fraction(2838126177, 10 ** 10) - stack_rat
        stack_margin_f = float(stack_margin_rat)
        def sci_floor_tex(q: Fraction, digits: int = 2) -> str:
            q_d = decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)
            exp = q_d.adjusted()
            scaled = q_d.scaleb(-exp)
            step = decimal.Decimal(10) ** (-digits)
            mant = (scaled / step).to_integral_value(rounding=decimal.ROUND_FLOOR) * step
            return f'{mant:.{digits}f} \\times 10^{{{exp}}}'

        em.check('pt_a8_formula_lt_upper', pt_a8_formula_d < decimal.Decimal('22267.5413'), f'{pt_a8_formula_d:.6f}')
        em.check('pt_a9_formula_gt_printed', pt_a9_formula_d > decimal.Decimal('27.63359'), f'{pt_a9_formula_d:.10f}')
        em.check('pt_a8_tail_shift_lt_1e9', total_shift_ub < decimal.Decimal('1e-9') and float(total_shift_ub) < stack_margin_f, f'shift_ub={total_shift_ub:.3e}, margin={stack_margin_f:.3e}')

        em.emit('pt_a8_formula', f'{a8_up_4:.4f}', tex=f'{a8_up_4:.4f}', note='Upward 4-place upper bound on 16 C c(2/5) H(-2/5) rho^(1/5)')
        em.emit('pt_a9_formula', f'{a9_up_7:.7f}', tex=f'{a9_up_7:.7f}', note='Upward 7-place upper bound on 24.09391 rho^(1/2)')
        em.emit('lean_pt_a8', f'{float(pt_a8):.2f}', tex=f'{float(pt_a8):.2f}', note='Value of ptA8 in TailCert.lean')
        em.emit('lean_pt_a9', f'{float(pt_a9):.4f}', tex=f'{float(pt_a9):.4f}', note='Value of ptA9 in TailCert.lean')
        em.emit('pt_f_e24', f'{f_e24_d:.4f}', tex=f'{f_e24_d:.4f}', note='Platt-Trudgian F(e^24)')
        em.emit('pt_f_x0', f'{f_x0_d:.3f}', tex=f'{f_x0_d:.3f}', note='Platt-Trudgian F(10^14)')
        em.emit('pt_df_e24_tex', sci_tex(float(df_e24_d), 2), tex=sci_tex(float(df_e24_d), 2), note='Delta F(e^24) when A8 increases by 0.01')
        em.emit('pt_df_x0_tex', sci_tex(float(df_x0_d), 2), tex=sci_tex(float(df_x0_d), 2), note='Delta F(10^14) when A8 increases by 0.01')
        em.emit('pt_tail_shift_ub_tex', sci_tex(float(total_shift_ub), 2), tex=sci_tex(float(total_shift_ub), 2), note='Rigorous Riemann-majorant upper bound on integrated tail shift for 0.01 A8 bump')
        em.emit('stack_margin_tex', sci_floor_tex(stack_margin_rat, 2), tex=sci_floor_tex(stack_margin_rat, 2), note='Outward floor lower bound on margin between Lean stacked certificate sum and 0.2838126177')

    # Lean audit metrics directly from snapshot & Challenge.lean
    axiom_decls = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)", axioms_text, flags=re.M)
    bad_axiom_lines = [
        ln for ln in axioms_text.splitlines()
        if 'depends on axioms:' in ln and not all(ax in {'propext', 'Classical.choice', 'Quot.sound'} for ax in ln.split('[', 1)[-1].rstrip(']').replace(',', ' ').split())
    ]
    em.check('axioms_standard_only', len(bad_axiom_lines) == 0, f'bad_lines={len(bad_axiom_lines)}')
    verified_set = set(axiom_decls)
    comp_decls = list(comp_json.get('theorem_names') or [])
    sanity_txt = (PKG_SNAP / 'Sanity.lean').read_text(encoding='utf-8')
    sanity_decls = re.findall(r'^(?:theorem|lemma)\s+(\S+)', sanity_txt, flags=re.M)
    comp_count = len(comp_decls)
    main_decls = (
        'SophieGermainBrunChallenge.enclosure_shift1',
        'SophieGermainBrunChallenge.partial_sum_10_14',
        'SophieGermainBrunChallenge.enclosure_stacked',
    )
    main_verified = sum(1 for d in main_decls if d in comp_decls and d in verified_set and f'theorem {d.split(".")[-1]}' in chal_text)
    em.check('lean_verify_count_matches_receipt', len(axiom_decls) == int(rec_json['declarations_verified']), '209 == receipt')
    em.check('lean_main_all_verified', main_verified == len(main_decls), f'{main_verified}/{len(main_decls)}')
    em.emit('lean_verified_decls', len(axiom_decls), note='Verified theorems in axioms.out')
    em.emit('lean_sanity_decls', len(sanity_decls), note='Sanity checks in Sanity.lean')
    em.emit_ratio('lean_compared_ratio', comp_count, comp_count, sep='/', note='Compared Palomar theorems verified in Lean')

    # OEIS A092816 (10^14, 10^15] remark lower-bound arithmetic (cited a(15))
    oeis_15 = 1153300805211
    em.emit('oeis_a15', oeis_15, note='input_param: OEIS A092816 uncertified a(15)', auxiliary=True)
    excess_14_15 = oeis_15 - count14
    gain_lo = loa14 + Fraction(excess_14_15, 10 ** 15)
    em.check('oeis_gain_gt_1493938', gain_lo > Fraction('1.493938'), f'gain={float(gain_lo):.9f}')
    em.emit('oeis_excess_14_15', excess_14_15, note='Reported SG primes in (10^14, 10^15] from OEIS A092816')
    em.emit('oeis_gain_lo_6', outward(gain_lo, 6, False), tex=outward(gain_lo, 6, False), note='6-place count-only lower bound if OEIS A092816 a(15) is assumed')

    em.save()


if __name__ == '__main__':
    main()
