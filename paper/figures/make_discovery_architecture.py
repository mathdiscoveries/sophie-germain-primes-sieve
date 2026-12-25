#!/usr/bin/env python3
"""Discovery and proof architecture for Draft 3, drawn at print scale (7.10 in x 3.95 in).

Three columns: (i) what was found, (ii) how it was found, (iii) how each
part is proved. Reads counts and bounds dynamically from trust-boundary.json,
lean-snapshot/SophieGermainBrun/axioms.out, lean-snapshot/comparator.json,
numbers.json, and cert/tail.out so the figure stays pinned to verified artifacts.
Writes discovery_architecture.png and discovery_architecture.out.
"""

from __future__ import annotations

import json
import pathlib
import re

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parent
AXIOMS = PAPER / 'lean-snapshot/SophieGermainBrun/axioms.out'
COMPARATOR = PAPER / 'lean-snapshot/comparator.json'
NUMBERS = PAPER / 'numbers.json'
TAIL = PAPER / 'cert/tail.out'

W, H = 7.10, 3.95
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER = '#4A5568', '#EDF3F7', '#FDF6E7'
FS = 8.0


def census() -> tuple[int, int, int, dict[str, int], dict[str, int], int, int]:
    """Return axiom decl count, compared theorem count, total claims, tier counts, main tier counts, uncond, cond."""
    names = re.findall(
        r"^'([^']+)' (?:depends on axioms|does not depend)",
        AXIOMS.read_text(encoding='utf-8'),
        flags=re.M,
    )
    comp = json.loads(COMPARATOR.read_text(encoding='utf-8'))
    ncomp = len(comp.get('theorem_names') or [])
    claims = json.loads((PAPER / 'trust-boundary.json').read_text(encoding='utf-8'))['claims']
    tiers: dict[str, int] = {}
    main_t: dict[str, int] = {}
    uncond_c = 0
    cond_c = 0
    for c in claims:
        tiers[c['tier']] = tiers.get(c['tier'], 0) + 1
        if str(c.get('external_hypothesis') or '').strip():
            cond_c += 1
        else:
            uncond_c += 1
        if c.get('in_main', True):
            main_t[c['tier']] = main_t.get(c['tier'], 0) + 1
    return len(names), ncomp, len(claims), tiers, main_t, uncond_c, cond_c


def box(ax, x: float, y: float, w: float, h: float, fill: str, edge: str = NAVY, lw: float = 0.8) -> None:
    ax.add_patch(
        FancyBboxPatch(
            (x, y),
            w,
            h,
            boxstyle='round,pad=0,rounding_size=0.012',
            linewidth=lw,
            edgecolor=edge,
            facecolor=fill,
            transform=ax.transAxes,
        )
    )


def badge(ax, x: float, y: float, text: str, fill: str, ink: str = 'white', w: float = 0.145) -> None:
    ax.add_patch(
        FancyBboxPatch(
            (x, y - 0.022),
            w,
            0.044,
            boxstyle='round,pad=0,rounding_size=0.01',
            linewidth=0,
            facecolor=fill,
            transform=ax.transAxes,
        )
    )
    ax.text(
        x + w / 2,
        y,
        text,
        transform=ax.transAxes,
        fontsize=FS - 0.2,
        color=ink,
        ha='center',
        va='center',
        fontweight='bold',
    )


def lines(ax, x: float, y: float, rows: list[str], dy: float = 0.050, color: str = INK, size: float = FS) -> None:
    for i, s in enumerate(rows):
        ax.text(x, y - dy * i, s, transform=ax.transAxes, fontsize=size, color=color, va='center', ha='left')


def main() -> None:
    ndecl, ncomp, nclaims, tiers, main_t, uncond_c, cond_c = census()
    assert sum(tiers.values()) == nclaims
    vals = json.loads(NUMBERS.read_text(encoding='utf-8'))['values']
    checks = json.loads(NUMBERS.read_text(encoding='utf-8'))['checks']
    checks_ok = sum(1 for ch in checks if ch.get('ok'))

    lower = vals['encl_lo_7']['raw']
    upper = vals['encl_shift1_hi_7']['raw']
    landed = vals['encl_landed_hi_7']['raw']
    cond = vals['encl_stacked_hi_7']['raw']
    pi14 = vals['pi_10_14']['tex']
    big14 = vals['largest_sg_14']['tex']
    shift_pieces = f"{int(vals['shift_pieces_count']['raw']):,}"
    stack_pieces = f"{int(vals['stack_pieces_count']['raw']):,}"
    py_pieces = f"{int(vals['py_grid_pieces']['raw']):,}"

    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    t = ax.transAxes

    cols = [(0.008, 0.302), (0.318, 0.330), (0.656, 0.336)]
    heads = ['(i)  What was found', '(ii)  How it was found', '(iii)  How each part is proved']
    for (x, w), head in zip(cols, heads):
        box(ax, x, 0.014, w, 0.972, 'white', edge='#A6BCCB')
        ax.text(x + 0.012, 0.946, head, transform=t, fontsize=FS + 0.8, fontweight='bold', color=DARK, va='center')

    # Column (i): Results
    x, w = cols[0]
    groups = [
        (
            TINT,
            NAVY,
            0.892,
            [
                r'$%s < S_{2,1} < %s$' % (lower, upper),
                r'Sophie Germain primes $p \leq 10^{14}$:',
                r'$\ \ $count $%s$,' % pi14,
                r'$\ \ $largest $%s$,' % big14,
                r'$\ \ $$S(10^{14})$ pinned to $22$ places',
                r'$\ \ $landed baseline $< %s$' % landed,
            ],
        ),
        (
            AMBER,
            GOLD,
            0.505,
            [
                r'conditional under Hypothesis H:',
                r'$\ \ $$S_{2,1} < %s$' % cond,
            ],
        ),
    ]
    for fill, edge, y0, rows in groups:
        hgt = 0.049 * len(rows) + 0.032
        box(ax, x + 0.010, y0 - hgt, w - 0.020, hgt, fill, edge=edge)
        lines(ax, x + 0.018, y0 - 0.040, rows, dy=0.049)
    lines(
        ax,
        x + 0.018,
        0.255,
        [
            'earlier (Wagstaff 2021):',
            r'$\ \ $$1.4898 < S_{2,1} < 1.8027$',
            r'$\ \ $from $S(10^{13})$',
        ],
        dy=0.050,
        color=MUTED,
    )

    # Column (ii): Methods
    x, w = cols[1]
    stages = [
        (
            r'1  Paired sieves to $10^{14}$',
            [
                r'residue classes ($2^{96}$), Eratosthenes',
                r'($10^{30}$), local replays & Pratt/gap certs',
            ],
        ),
        (
            '2  Discrete Abel tail sum',
            [
                r'raw RV table + $2\sqrt{y}$ (no $D(L)$);',
                r'%s Shift-1 & %s Stacked pieces' % (shift_pieces, stack_pieces),
            ],
        ),
        (
            '3  Quarantined Hypothesis H',
            [
                r'shifted Platt–Trudgian ($y \geq e^{24}$);',
                r'isolated in Prop. 3 and Lemma 9',
            ],
        ),
        (
            '4  Independent $D(L)$ cross-check',
            [
                r'%s-piece Python check' % py_pieces,
                r'confirms uncond. $10$-place tail',
            ],
        ),
    ]
    y = 0.902
    for i, (head, rows) in enumerate(stages):
        box(ax, x + 0.010, y - 0.185, w - 0.020, 0.185, TINT)
        ax.text(x + 0.018, y - 0.036, head, transform=t, fontsize=FS, fontweight='bold', color=NAVY, va='center')
        lines(ax, x + 0.018, y - 0.092, rows, dy=0.050)
        if i < len(stages) - 1:
            ax.annotate(
                '',
                xy=(x + w / 2, y - 0.213),
                xytext=(x + w / 2, y - 0.185),
                xycoords=t,
                textcoords=t,
                arrowprops=dict(arrowstyle='-|>', color=NAVY, lw=0.9, mutation_scale=7),
            )
        y -= 0.213

    # Column (iii): Proof Architecture
    x, w = cols[2]
    nmain = sum(main_t.values())
    main_lean = main_t.get('lean_kernel', 0)
    all_lean = tiers.get('lean_kernel', 0)
    cards = [
        (
            0.840,
            0.265,
            'Pure Lean 4 Kernel',
            NAVY,
            'white',
            0.168,
            [
                '%d/%d compared; %d uncond, %d cond' % (ncomp, nclaims, uncond_c, cond_c),
                '%d verified decls; 0 sorry,' % ndecl,
                '3 standard axioms only',
                'Thm. 1, Props. 2–4, Lemmas 5–9',
            ],
        ),
        (
            0.545,
            0.255,
            'Leaf Hypotheses',
            GOLD,
            'white',
            0.156,
            [
                r'1. Certified $10^{14}$ sieve totals',
                r'2. Riesel–Vaughan (1983) 22 rows',
                '3. Hypothesis H (Prop. 3 / Lem. 9)',
            ],
        ),
        (
            0.260,
            0.220,
            'Hermetic Replay',
            DARK,
            'white',
            0.156,
            [
                '%d/%d compute checks PASS;' % (checks_ok, len(checks)),
                'paired sieve & tail cross-checks',
            ],
        ),
    ]
    for y_top, card_h, title_b, fill, ink, bw, rows in cards:
        box(ax, x + 0.010, y_top - card_h + 0.045, w - 0.020, card_h, 'white', edge='#A6BCCB')
        badge(ax, x + 0.018, y_top + 0.010, title_b, fill, ink, w=bw)
        lines(ax, x + 0.018, y_top - 0.044, rows, dy=0.047)

    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)
    plt.close(fig)
    receipt = [
        'discovery_architecture.png %.3f in x %.3f in at 300 DPI' % (W, H),
        'minimum label size %.1f pt at print scale' % FS,
        'declarations in axioms.out: %d; compared: %d' % (ndecl, ncomp),
        'claims by tier: %s; main results by tier: %s' % (json.dumps(tiers, sort_keys=True), json.dumps(main_t, sort_keys=True)),
    ]
    (HERE / 'discovery_architecture.out').write_text('\n'.join(receipt) + '\n', encoding='utf-8')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
