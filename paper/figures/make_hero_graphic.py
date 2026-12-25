#!/usr/bin/env python3
"""Page-1 hero banner, drawn at 1:1 print scale (6.10 in x 1.55 in, 300 DPI).

Three panels: the partial sums S(x) at the checkpoints of table A; the two
bounds (a) and (b) of the tail lemma for the count N(t) of Sophie Germain primes
in (10^14, t]; and the enclosures of S_{2,1}. The checkpoints are read from
cert/data/sieve-a-results.tsv, the bounds from cert/tail.py's table of rows
(floating point is used for drawing only), and the enclosure ends from
cert/tail.out. Every label is at least 8 pt at print size.
Writes hero_graphic.png and hero_graphic.out.
"""
# Standard Library
import importlib.util
import math
import pathlib
import re

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
CERT = HERE.parent / 'cert'
W, H = 6.10, 1.55
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER = '#4A5568', '#EDF3F7', '#FDF6E7'
FS = 8.0
X0 = 10 ** 14
C2 = 0.6601618158468696


def load_tail():
    spec = importlib.util.spec_from_file_location('tail', CERT / 'tail.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def checkpoints():
    rows = []
    lines = (CERT / 'data' / 'sieve-a-results.tsv').read_text().splitlines()
    for line in lines[1:]:
        x, _, low = line.split('\t')[:3]
        x = int(x)
        if x == 10 ** round(math.log10(x)):
            rows.append((math.log10(x), int(low) / 2 ** 96))
    return rows


def enclosures():
    text = (CERT / 'tail.out').read_text()
    upper = re.search(r'unconditional.*S < ([\d.]+) \(7', text).group(1)
    cond = re.search(r'hypothesis H.*S < ([\d.]+) \(7', text).group(1)
    lower = re.search(r'lower end: S > ([\d.]+) \(7', text).group(1)
    return float(lower), float(upper), float(cond)


def panel(ax, x0, w, title, fill):
    ax.add_patch(FancyBboxPatch(
        (x0, 0.03), w, 0.94, boxstyle='round,pad=0,rounding_size=0.02',
        linewidth=0.8, edgecolor=NAVY, facecolor=fill,
        transform=ax.transAxes))
    ax.text(x0 + 0.012, 0.875, title, transform=ax.transAxes,
            fontsize=FS + 0.5, fontweight='bold', color=DARK, va='center',
            ha='left')


def style(sub):
    for side in ('top', 'right'):
        sub.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        sub.spines[side].set_color(MUTED)
        sub.spines[side].set_linewidth(0.6)
    sub.tick_params(labelsize=FS, colors=INK, length=2, width=0.6, pad=1.5)
    sub.patch.set_alpha(0)


def bound_a(tail, t):
    s = math.log(t)
    d = float(tail.DV[tail.key_at(s)])
    return 16 * C2 * t / (s * (d + s)) - PI0


def bound_b(tail, t):
    y = t - X0 + 1
    s = math.log(y)
    if s < tail.KEYS[0]:
        return y / 2 + 1
    d = float(tail.DV[tail.key_at(s)])
    return 16 * C2 * y / (s * (d + s))


PI0 = 132822315652


def main():
    tail = load_tail()
    pts = checkpoints()
    lower, upper, cond = enclosures()
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    cols = [(0.005, 0.315), (0.330, 0.330), (0.670, 0.325)]
    panel(ax, *cols[0], r'Partial sums $S(x)$', TINT)
    panel(ax, *cols[1], r'Two bounds for $N(t)$', TINT)
    panel(ax, *cols[2], r'Enclosures of $S_{2,1}$', AMBER)

    # Panel 1: S(x) at powers of ten.
    sub = fig.add_axes([0.065, 0.20, 0.235, 0.56])
    style(sub)
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    sub.plot(xs, ys, color=NAVY, lw=1.0, marker='o', ms=2.2, zorder=2)
    sub.plot([13], [ys[xs.index(13)]], 'o', ms=3.6, color=MUTED, zorder=3)
    sub.plot([14], [ys[-1]], 'o', ms=4.2, color=GOLD, zorder=3)
    sub.set_xlim(0.5, 15.2)
    sub.set_ylim(1.0, 1.56)
    sub.set_xticks([1, 5, 10, 14])
    sub.set_xticklabels([r'$10$', r'$10^{5}$', r'$10^{10}$', r'$10^{14}$'])
    sub.set_yticks([1.0, 1.25, 1.5])
    sub.text(14.1, ys[-1] + 0.035, 'here', fontsize=FS, color=GOLD,
             ha='right', va='bottom')
    sub.text(12.6, ys[xs.index(13)] - 0.075, 'Wagstaff', fontsize=FS,
             color=MUTED, ha='right', va='top')

    # Panel 2: the ratio of the shifted-interval bound to the landed bound.
    sub = fig.add_axes([0.390, 0.20, 0.250, 0.56])
    style(sub)
    logs = [14 + 0.005 * k for k in range(1, 801)]
    ratio = [bound_b(tail, 10 ** u) / bound_a(tail, 10 ** u) for u in logs]
    sub.plot(logs, ratio, color=NAVY, lw=1.1)
    sub.axhline(1, color=GOLD, lw=0.8, ls='--')
    sub.set_xlim(14, 18)
    sub.set_ylim(0, 2.2)
    sub.set_xticks([14, 15, 16, 17, 18])
    sub.set_xticklabels([r'$10^{14}$', '', r'$10^{16}$', '', r'$10^{18}$'])
    sub.set_yticks([0, 1, 2])
    sub.text(14.1, 2.1, r'shifted$\,/\,$landed ($D(L)$)', fontsize=FS, color=INK,
             va='top')
    sub.text(17.9, 0.55, 'shifted is smaller', fontsize=FS, color=GOLD,
             ha='right', va='top')

    # Panel 3: enclosures on a number line.
    x_lo, x_hi = 1.48, 1.81
    base = 0.745

    def at(v):
        return base + 0.17 * (v - x_lo) / (x_hi - x_lo)

    rows = [(0.66, 1.4898, 1.8027, MUTED, 'Wagstaff 2021'),
            (0.45, lower, upper, NAVY, 'Theorem 1'),
            (0.24, lower, cond, GOLD, 'under H')]
    for y, lo, hi, color, label in rows:
        ax.plot([at(lo), at(hi)], [y, y], color=color, lw=2.4,
                solid_capstyle='butt', transform=ax.transAxes)
        ax.text(at(lo) - 0.004, y, '%.4f' % (math.floor(lo * 1e4) / 1e4), fontsize=FS, color=INK,
                ha='right', va='center', transform=ax.transAxes)
        ax.text(at(hi) + 0.004, y, '%.4f' % (math.ceil(hi * 1e4) / 1e4), fontsize=FS, color=INK,
                ha='left', va='center', transform=ax.transAxes)
        ax.text((at(lo) + at(hi)) / 2, y + 0.06, label, fontsize=FS,
                color=color, ha='center', va='bottom',
                transform=ax.transAxes)
    fig.savefig(HERE / 'hero_graphic.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero_graphic.png %.3f in x %.3f in at 300 DPI (aspect %.3f)'
        % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % FS,
        'checkpoints drawn: %d (powers of ten from table A)' % len(pts),
        'enclosure ends from cert/tail.out: %s, %s, %s' % (lower, upper,
                                                         cond),
    ]
    (HERE / 'hero_graphic.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
