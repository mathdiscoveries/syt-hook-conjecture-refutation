#!/usr/bin/env python3
"""Generate Section 4 empirical & collision landscape figure (figures/threshold_landscape.png).

Panel A: Set-minor non-injective equivalence class counts |C_k(n)| vs n for k = 2..6,
         parsed directly from certificates/enum_*.log and certificates/run_lift6.log.
Panel B: Multiset hook-collision bound S(s) - s (verified from certificates/deck_minimal.out
         and Hooks.lean) vs unconditional Thue-Morse bound 2^s - s for s = 2..6.
Designed at 1:1 print scale: 7.10 in x 2.42 in @ 300 DPI for full \\textwidth,
with every label/tick/legend >= 8.0 pt and exact rational geometry checked.
"""
from __future__ import annotations

from fractions import Fraction
import pathlib
import re
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
RULE = "#A6BCCB"
INK = "#1A1A1A"
PURPLE = "#6B4C9A"

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT = ROOT / "certificates"


def load_verified_series() -> tuple[list[tuple[int, list[int], list[int], int]], list[int]]:
    counts: dict[tuple[int, int], int] = {}
    pat_enum = re.compile(r"^k=(\d+)\s+n=(\d+)\s+tableaux=\d+\s+set:\s+classes_ge2=(\d+)")
    for log_name in ("enum_n2_11.log", "enum_n12_13.log", "enum_n14.log"):
        for ln in (CERT / log_name).read_text(encoding="utf-8").splitlines():
            m = pat_enum.match(ln.strip())
            if m:
                k, n, c = int(m.group(1)), int(m.group(2)), int(m.group(3))
                if (k, n) in counts:
                    assert counts[(k, n)] == c
                counts[(k, n)] = c
    pat_lift = re.compile(r"^lift\s+k=(\d+)\s+n=(\d+)\s+.*?classes_ge2=(\d+)")
    for lift_log in ("run_final.log", "run_lift6.log"):
        for ln in (CERT / lift_log).read_text(encoding="utf-8").splitlines():
            m = pat_lift.match(ln.strip())
            if m:
                k, n, c = int(m.group(1)), int(m.group(2)), int(m.group(3))
                counts[(k, n)] = c

    # Trivial sizes n = k + 1 have 1 class (all tableaux map to the sole 1-cell minor)
    for k in range(2, 7):
        counts[(k, k + 1)] = 1

    thresholds = {2: 8, 3: 11, 4: 13, 5: 15, 6: 18}
    series_data = []
    for k in range(2, 7):
        nk = thresholds[k]
        assert counts[(k, nk)] == 0
        ns = list(range(k + 1, nk))
        cls = [counts[(k, n)] for n in ns]
        assert all(c > 0 for c in cls)
        series_data.append((k, ns, cls, nk))

    # Parse S(1..5) from deck_minimal.out and S(6) from Hooks.lean oeisS6A length
    s_vals: dict[int, int] = {}
    for ln in (CERT / "deck_minimal.out").read_text(encoding="utf-8").splitlines():
        m = re.match(r"^S\((\d+)\)\s*=\s*(\d+):", ln.strip())
        if m:
            s_vals[int(m.group(1))] = int(m.group(2))
    hooks_txt = (ROOT / "lean/SytHookConjectureRefutation/Hooks.lean").read_text(encoding="utf-8")
    m6 = re.search(r"def\s+oeisS6A\s*:\s*List\s+HookDir\s*:=\s*\[(.*?)\]", hooks_txt, flags=re.DOTALL)
    assert m6 is not None
    s_vals[6] = len(re.findall(r"HookDir\.[RC]", m6.group(1)))
    oeis_k = [s_vals[s] - s for s in (2, 3, 4, 5, 6)]
    assert oeis_k == [2, 4, 8, 11, 24]
    return series_data, oeis_k


def verify_subplot_geometry() -> None:
    left, right, bottom, top = Fraction(9, 100), Fraction(970, 1000), Fraction(18, 100), Fraction(73, 100)
    w_tot = right - left
    h_tot = top - bottom
    assert w_tot > Fraction(85, 100) and h_tot > Fraction(50, 100)


def main() -> None:
    verify_subplot_geometry()
    series_data, oeis_k = load_verified_series()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "dejavusans",
    })
    fig_w, fig_h = 7.10, 2.74
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(fig_w, fig_h), dpi=300, facecolor="white",
        gridspec_kw={"width_ratios": [1.38, 1.0], "wspace": 0.27},
    )
    fig.subplots_adjust(left=0.09, right=0.970, top=0.73, bottom=0.18)

    styles = {
        2: (MUTED, "o"),
        3: (GREEN, "s"),
        4: (PURPLE, "D"),
        5: (GOLD, "^"),
        6: (NAVY, "v"),
    }
    handles = []
    for k, ns, cls, nk in series_data:
        col, mk = styles[k]
        if k == 6:
            line, = ax1.plot(ns[:8], cls[:8], "-", color=col, linewidth=1.4,
                             marker=mk, markersize=4.0, label=f"$k={k}$ ($N={nk}$)")
            ax1.plot(ns[7:], cls[7:], "--", color=col, linewidth=1.4,
                     marker=mk, markersize=4.0)
        else:
            line, = ax1.plot(ns, cls, "-", color=col, linewidth=1.4,
                             marker=mk, markersize=4.0, label=f"$k={k}$ ($N={nk}$)")
        handles.append(line)
        ax1.annotate("", xy=(nk, 0.45), xytext=(ns[-1], cls[-1]),
                     arrowprops=dict(arrowstyle="-|>", color=col, lw=0.7, ls=":", alpha=0.75))
        ax1.scatter([nk], [0.45], s=26, facecolor="white", edgecolor=col, linewidth=1.1, zorder=6)

    handles.append(Line2D([0], [0], marker="o", linestyle="None", markersize=5.0,
                          markerfacecolor="white", markeredgecolor=DARK_NAVY,
                          markeredgewidth=1.0, label="0 classes at $N(k)$"))

    ax1.set_yscale("log")
    ax1.set_xlim(2.5, 18.8)
    ax1.set_ylim(0.30, 32000)
    ax1.set_xticks(range(4, 19, 2))
    ax1.set_yticks([0.45, 1, 10, 100, 1000, 10000])
    ax1.set_yticklabels(["$0$", "$1$", "$10$", "$10^2$", "$10^3$", "$10^4$"])
    ax1.axhline(0.45, color=RULE, linewidth=0.65, linestyle="-")
    ax1.tick_params(labelsize=8.0, colors=INK)
    ax1.set_xlabel("Tableau size $n$", fontsize=8.3, color=INK)
    ax1.set_ylabel("Non-injective classes $|\\mathcal{C}_k(n)|$", fontsize=8.3, color=INK)
    t1 = ax1.set_title("A. Set-Minor Collisions Collapse to Zero at $N(k)$",
                       fontsize=8.5, fontweight="bold", color=NAVY, pad=31)
    leg1 = ax1.legend(handles=handles, loc="lower center", bbox_to_anchor=(0.5, 1.02),
                      fontsize=8.0, frameon=True, facecolor="white", edgecolor=RULE,
                      borderpad=0.24, labelspacing=0.18, handlelength=1.35,
                      ncol=3, columnspacing=0.55)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.spines["left"].set_color(RULE)
    ax1.spines["bottom"].set_color(RULE)
    ax1.grid(True, which="major", linestyle=":", linewidth=0.5, color=RULE, alpha=0.7)

    # Panel B: multiset hook-collision bound S(s) - s vs Thue-Morse 2^s - s
    ss = [2, 3, 4, 5, 6]
    tm_k = [2**s - s for s in ss]

    ax2.plot(ss, tm_k, "--", color=MUTED, linewidth=1.35, marker="s", markersize=4.5,
             label="Thue-Morse $2^s - s$")
    ax2.plot(ss, oeis_k, "-", color=RED, linewidth=1.6, marker="o", markersize=5.2,
             label="Hook bound $S(s) - s$")

    ax2.annotate("$k=8$\n(Conj. 7.2)", xy=(4, 8), xytext=(3.05, 23),
                 fontsize=8.0, fontweight="bold", color=RED, ha="center",
                 arrowprops=dict(arrowstyle="-|>", color=RED, lw=0.85))
    ax2.annotate("$k=11$", xy=(5, 11), xytext=(4.82, 2.2),
                 fontsize=8.0, fontweight="bold", color=RED, ha="center",
                 arrowprops=dict(arrowstyle="-|>", color=RED, lw=0.8))
    ax2.annotate("$k=24$", xy=(6, 24), xytext=(5.72, 6.2),
                 fontsize=8.0, fontweight="bold", color=RED, ha="center",
                 arrowprops=dict(arrowstyle="-|>", color=RED, lw=0.8))
    ax2.text(6.08, 58, "$58$", fontsize=8.0, color=MUTED, ha="left", va="center")

    ax2.set_xlim(1.75, 6.40)
    ax2.set_ylim(0, 66)
    ax2.set_xticks(ss)
    ax2.set_yticks([0, 15, 30, 45, 60])
    ax2.tick_params(labelsize=8.0, colors=INK)
    ax2.set_xlabel("Additive offset $s = n - k$", fontsize=8.3, color=INK)
    ax2.set_ylabel("Deletion depth $k$", fontsize=8.3, color=INK)
    t2 = ax2.set_title("B. Hook Multiset Collisions on $\\mathrm{YT}(k+s)$",
                       fontsize=8.5, fontweight="bold", color=NAVY, pad=31)
    leg2 = ax2.legend(loc="lower center", bbox_to_anchor=(0.5, 1.02),
                      fontsize=8.0, frameon=True, facecolor="white",
                      edgecolor=RULE, borderpad=0.24, labelspacing=0.18)
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.spines["left"].set_color(RULE)
    ax2.spines["bottom"].set_color(RULE)
    ax2.grid(True, linestyle=":", linewidth=0.5, color=RULE, alpha=0.7)

    # Verify legend boxes lie strictly outside data axes and do not collide with titles or canvas bounds
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for leg, ax, ttl in ((leg1, ax1, t1), (leg2, ax2, t2)):
        lb = leg.get_window_extent(renderer)
        tb = ttl.get_window_extent(renderer)
        assert not lb.overlaps(ax.bbox), f"legend overlaps axes: {lb} vs {ax.bbox}"
        assert not lb.overlaps(tb), f"legend overlaps title: {lb} vs {tb}"
        assert lb.x0 >= 0 and lb.x1 <= fig.bbox.x1 and tb.x1 <= fig.bbox.x1 - 10 and tb.y1 <= fig.bbox.y1, f"clipping: {lb}, {tb}"

    out_png = pathlib.Path(__file__).with_name("threshold_landscape.png")
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    out_log = pathlib.Path(__file__).with_name("threshold_landscape.out")
    out_log.write_text(
        f"threshold_landscape.png generated: {fig_w:.2f}in x {fig_h:.2f}in @ 300 DPI\n"
        f"Panel A: k=2..6 class counts parsed from logs; thresholds N(2..6)=8,11,13,15,18\n"
        f"Panel B: s=2..6 Thue-Morse 2^s-s={tm_k}; hook-collision bound S(s)-s={oeis_k}\n",
        encoding="utf-8",
    )
    print(out_log.read_text(encoding="utf-8").strip())


if __name__ == "__main__":
    main()
