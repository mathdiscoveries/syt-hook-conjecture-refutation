#!/usr/bin/env python3
"""Generate Page-1 dedicated 1:1 print-scale wide hero graphic (figures/hero_graphic.png).

Target print box: 5.65 in x 1.35 in (aspect ratio 113/27 = 4.185:1, within 3.2:1..4.2:1)
at 300 DPI. Placed at width=0.835\\linewidth inside \\graphicalabstract (~5.66 in true
width, scale ~1.002x), so every label renders at >= 8.0 pt true print size.
Verifies exact rational bounding-box non-overlap, aspect ratio bounds, and equal
12-cell hook areas using fractions.Fraction.
"""
from __future__ import annotations

from fractions import Fraction
import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
RED = "#A62626"
RED_BG = "#FCEAEA"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def _boxes_disjoint(b1: tuple[Fraction, Fraction, Fraction, Fraction],
                    b2: tuple[Fraction, Fraction, Fraction, Fraction]) -> bool:
    x1, y1, w1, h1 = b1
    x2, y2, w2, h2 = b2
    return (x1 + w1 <= x2) or (x2 + w2 <= x1) or (y1 + h1 <= y2) or (y2 + h2 <= y1)


def verify_geometric_and_math_invariants() -> dict[str, str]:
    fig_w = Fraction(565, 100)   # 5.65 in
    fig_h = Fraction(135, 100)   # 1.35 in
    ar = fig_w / fig_h           # 113 / 27 ~= 4.185
    assert Fraction(32, 10) <= ar <= Fraction(42, 10), f"aspect ratio out of spec: {ar}"

    # Panel normalized boxes [x, y, w, h] in figure-inch coordinates
    pA = (Fraction(3, 1000) * fig_w, Fraction(20, 1000) * fig_h,
          Fraction(444, 1000) * fig_w, Fraction(960, 1000) * fig_h)
    pB = (Fraction(455, 1000) * fig_w, Fraction(20, 1000) * fig_h,
          Fraction(252, 1000) * fig_w, Fraction(960, 1000) * fig_h)
    pC = (Fraction(714, 1000) * fig_w, Fraction(20, 1000) * fig_h,
          Fraction(284, 1000) * fig_w, Fraction(960, 1000) * fig_h)
    for box in (pA, pB, pC):
        x, y, w, h = box
        assert x >= 0 and y >= 0 and w > 0 and h > 0
        assert x + w <= fig_w and y + h <= fig_h
    assert _boxes_disjoint(pA, pB) and _boxes_disjoint(pB, pC) and _boxes_disjoint(pA, pC)

    # Hook diagram cell geometry in Panel A (exact rational area conservation)
    cw = Fraction(160, 1000)
    ch = Fraction(122, 1000)
    arm_T = [1, 2, 3, 6, 10, 11]
    leg_T = [4, 5, 7, 8, 9, 12]
    arm_Tp = [1, 5, 6, 8, 12]
    leg_Tp = [2, 3, 4, 7, 9, 10, 11]
    assert sorted(arm_T + leg_T) == list(range(1, 13))
    assert sorted(arm_Tp + leg_Tp) == list(range(1, 13))
    area_T = (len(arm_T) + len(leg_T)) * cw * ch
    area_Tp = (len(arm_Tp) + len(leg_Tp)) * cw * ch
    assert area_T == area_Tp == 12 * cw * ch == Fraction(732, 3125)

    # Disjointness of T cells, T' cells, and summary card inside Panel A
    x_T = Fraction(42, 1000)
    x_Tp = x_T + 6 * cw + Fraction(34, 1000)
    y_arm = Fraction(50, 1000) + 7 * ch
    cells_T = [(x_T + j * cw, y_arm, cw, ch) for j in range(len(arm_T))] + [
        (x_T, y_arm - i * ch, cw, ch) for i in range(1, len(leg_T) + 1)
    ]
    cells_Tp = [(x_Tp + j * cw, y_arm, cw, ch) for j in range(len(arm_Tp))] + [
        (x_Tp, y_arm - i * ch, cw, ch) for i in range(1, len(leg_Tp) + 1)
    ]
    rx0 = x_Tp + cw + Fraction(36, 1000)
    rx1 = pA[2] - Fraction(40, 1000)
    ry0 = Fraction(50, 1000)
    ry1 = y_arm - Fraction(38, 1000)
    res_card = (rx0, ry0, rx1 - rx0, ry1 - ry0)
    assert res_card[2] > 0 and res_card[3] > 0
    for c1 in cells_T:
        for c2 in cells_Tp:
            assert _boxes_disjoint(c1, c2)
        assert _boxes_disjoint(c1, res_card)
    for c2 in cells_Tp:
        assert _boxes_disjoint(c2, res_card)

    # Exact integer checks on displayed mathematical quantities
    f_vals = [17, 42, 43, 66, 75, 79, 84, 89]
    assert sum(f_vals) == math.comb(12, 8) == 495
    assert math.factorial(8) * sum(f_vals) == math.perm(12, 8) == 19958400
    assert 16 - 5 == 11 and 30 - 6 == 24
    ar_milli = (ar.numerator * 1000) // ar.denominator
    return {
        "aspect_ratio": f"{ar.numerator}/{ar.denominator} ({ar_milli // 1000}.{ar_milli % 1000:03d})",
        "hook_area_sq_in": f"{area_T.numerator}/{area_T.denominator}",
    }


def draw_hook(ax, x0, y0, arm, leg, cell_w, cell_h, arm_col, leg_col, title, title_xy):
    tx, ty, ha, va = title_xy
    ax.text(tx, ty, title, ha=ha, va=va, fontsize=8.6, fontweight="bold", color=DARK_NAVY)
    for j, val in enumerate(arm):
        fc = "#FFFFFF" if j == 0 else arm_col
        rect = Rectangle((x0 + j * cell_w, y0), cell_w, cell_h,
                         facecolor=fc, edgecolor=DARK_NAVY, linewidth=0.65)
        ax.add_patch(rect)
        ax.text(x0 + (j + 0.5) * cell_w, y0 + 0.5 * cell_h, str(val),
                ha="center", va="center", fontsize=8.4,
                fontweight="bold" if j == 0 else "normal", color=INK)
    for i, val in enumerate(leg, start=1):
        rect = Rectangle((x0, y0 - i * cell_h), cell_w, cell_h,
                         facecolor=leg_col, edgecolor=DARK_NAVY, linewidth=0.65)
        ax.add_patch(rect)
        ax.text(x0 + 0.5 * cell_w, y0 - (i - 0.5) * cell_h, str(val),
                ha="center", va="center", fontsize=8.4, color=INK)


def main() -> None:
    inv = verify_geometric_and_math_invariants()
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "dejavusans",
    })
    fig_w, fig_h = 5.65, 1.35
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=300, facecolor="white")

    # Panel A: Refutation of Conjecture 7.2 (left)
    axA_w = 0.444 * fig_w
    axA_h = 0.960 * fig_h
    axA = fig.add_axes([0.003, 0.020, 0.444, 0.960])
    axA.set_xlim(0, axA_w)
    axA.set_ylim(0, axA_h)
    axA.axis("off")

    bgA = FancyBboxPatch((0.02, 0.02), axA_w - 0.04, axA_h - 0.04,
                         boxstyle="round,pad=0.012,rounding_size=0.04",
                         facecolor=PANEL, edgecolor=RULE, linewidth=0.8)
    axA.add_patch(bgA)
    axA.text(axA_w * 0.5, axA_h - 0.042, "A. Conj. 7.2 Refuted ($k \\geq 8$)",
             ha="center", va="top", fontsize=8.2, fontweight="bold", color=NAVY)

    cw, ch = 0.160, 0.122
    y_arm = 0.050 + 7 * ch  # 0.904 in; top = 1.026 in
    x_T = 0.042
    x_Tp = x_T + 6 * cw + 0.034

    draw_hook(axA, x_T, y_arm, [1, 2, 3, 6, 10, 11], [4, 5, 7, 8, 9, 12],
              cw, ch, TINT, "#DCE7F0", "$T$",
              title_xy=(x_T + 3.0 * cw, y_arm - 1.08 * ch, "center", "top"))
    draw_hook(axA, x_Tp, y_arm, [1, 5, 6, 8, 12], [2, 3, 4, 7, 9, 10, 11],
              cw, ch, AMBER_BG, "#F6E3B4", "$T'$",
              title_xy=(x_Tp + 5 * cw + 0.055, y_arm + 0.5 * ch, "left", "center"))

    rx0 = x_Tp + cw + 0.036
    rx1 = axA_w - 0.040
    ry0, ry1 = 0.050, y_arm - 0.038
    resA = FancyBboxPatch((rx0, ry0), rx1 - rx0, ry1 - ry0,
                          boxstyle="round,pad=0.010,rounding_size=0.030",
                          facecolor="white", edgecolor=GOLD, linewidth=0.95)
    axA.add_patch(resA)
    rcx = 0.5 * (rx0 + rx1)
    axA.text(rcx, ry1 - 0.048, "Equal 8-minor $mM_8$", ha="center", va="top",
             fontsize=8.0, fontweight="bold", color=DARK_NAVY)
    axA.text(rcx, ry0 + 0.505, "19,958,400 sequences", ha="center", va="center",
             fontsize=8.0, color=INK)
    axA.text(rcx, ry0 + 0.310, "8 hooks: $8! \\cdot F(u)$", ha="center", va="center",
             fontsize=8.0, color=MUTED)
    axA.text(rcx, ry0 + 0.115, "Pad $s$: fails all $k \\geq 8$", ha="center", va="center",
             fontsize=8.0, fontweight="bold", color=RED)

    # Panel B: Set-Minor Thresholds N(k) vs Conj. 7.1 (center)
    axB = fig.add_axes([0.506, 0.235, 0.188, 0.590])
    ks_conj = [2, 3, 4, 5, 6, 7, 8]
    conj71 = [k * k + 2 * k for k in ks_conj]
    lb3k = [3 * k for k in ks_conj]
    exact_k = [1, 2, 3, 4, 5, 6]
    exact_n = [5, 8, 11, 13, 15, 18]
    tworow_k = [7, 8]
    tworow_n = [21, 24]

    line_conj, = axB.plot(ks_conj, conj71, "--", color=MUTED, linewidth=1.25)
    line_lb, = axB.plot(ks_conj, lb3k, "-", color=NAVY, linewidth=1.45)
    sc_ex = axB.scatter(exact_k, exact_n, s=24, color=GOLD, edgecolor=DARK_NAVY,
                        linewidth=0.75, zorder=5)
    sc_tw = axB.scatter(tworow_k, tworow_n, s=24, marker="^", facecolor="white",
                        edgecolor=NAVY, linewidth=1.0, zorder=5)

    axB.set_xlim(0.4, 9.1)
    axB.set_ylim(-14, 98)
    axB.set_xticks([2, 4, 6, 8])
    axB.set_yticks([0, 40, 80])
    axB.tick_params(labelsize=8.0, length=2.5, pad=2, colors=INK)
    axB.set_xlabel("$k$", fontsize=8.1, labelpad=1.5, color=INK)
    axB.set_ylabel("Size $n$", fontsize=8.0, labelpad=0.5, color=INK)
    axB.set_title("B. Set Threshold", fontsize=8.2, fontweight="bold",
                  color=NAVY, pad=4)
    axB.spines["top"].set_visible(False)
    axB.spines["right"].set_visible(False)
    axB.spines["left"].set_color(RULE)
    axB.spines["bottom"].set_color(RULE)
    axB.grid(True, linestyle=":", linewidth=0.5, color=RULE, alpha=0.7)

    lbl_conj = axB.text(8.95, 84, "$k^2+2k$", fontsize=8.0, color=MUTED, ha="right", va="bottom")
    lbl_lb = axB.text(9.05, 8.5, "$N(k) \\geq 3k$", fontsize=8.0, fontweight="bold",
                      color=NAVY, ha="right", va="top")
    lbl_box = axB.text(0.68, 46, "$N(3..6)$\n$11,13,15,18$", fontsize=8.0,
                       color=DARK_NAVY, ha="left", va="bottom",
                       bbox=dict(boxstyle="round,pad=0.14", facecolor=AMBER_BG, edgecolor=GOLD, linewidth=0.65))

    # Panel C: Multiset Additive Gap Fails (right)
    axC_w = 0.284 * fig_w
    axC_h = 0.960 * fig_h
    axC = fig.add_axes([0.714, 0.020, 0.284, 0.960])
    axC.set_xlim(0, axC_w)
    axC.set_ylim(0, axC_h)
    axC.axis("off")

    bgC = FancyBboxPatch((0.02, 0.02), axC_w - 0.04, axC_h - 0.04,
                         boxstyle="round,pad=0.012,rounding_size=0.04",
                         facecolor=PANEL, edgecolor=RULE, linewidth=0.8)
    axC.add_patch(bgC)
    axC.text(axC_w * 0.5, axC_h - 0.042, "C. Multiset $n = k + s$", ha="center", va="top",
             fontsize=8.2, fontweight="bold", color=NAVY)

    rows = [
        (0.930, "$s=4$", "$k \\leq 6$ ok", GREEN_BG, GREEN, "$k \\geq 8$ fails", RED_BG, RED),
        (0.655, "$s=5$", "$S(5)=16$", TINT, NAVY, "$k \\geq 11$ fails", RED_BG, RED),
        (0.380, "$s=6$", "$S(6)=30$", TINT, NAVY, "$k \\geq 24$ fails", RED_BG, RED),
    ]
    bh = 0.195
    for y, slab, left_txt, lbg, lfg, right_txt, rbg, rfg in rows:
        axC.text(0.042, y, slab, ha="left", va="center", fontsize=8.0, fontweight="bold", color=DARK_NAVY)
        b1 = FancyBboxPatch((0.335, y - bh / 2), 0.515, bh,
                            boxstyle="round,pad=0.008,rounding_size=0.025",
                            facecolor=lbg, edgecolor=lfg, linewidth=0.7)
        axC.add_patch(b1)
        axC.text(0.335 + 0.2575, y, left_txt, ha="center", va="center", fontsize=8.0, fontweight="bold", color=lfg)
        b2 = FancyBboxPatch((0.875, y - bh / 2), 0.685, bh,
                            boxstyle="round,pad=0.008,rounding_size=0.025",
                            facecolor=rbg, edgecolor=rfg, linewidth=0.7)
        axC.add_patch(b2)
        axC.text(0.875 + 0.3425, y, right_txt, ha="center", va="center", fontsize=8.0, fontweight="bold", color=rfg)

    footC = FancyBboxPatch((0.042, 0.050), axC_w - 0.084, 0.185,
                           boxstyle="round,pad=0.008,rounding_size=0.025",
                           facecolor="white", edgecolor=NAVY, linewidth=0.75)
    axC.add_patch(footC)
    axC.text(axC_w * 0.5, 0.050 + 0.0925, "Thue-Morse: no $n \\geq k + c$", ha="center", va="center",
             fontsize=8.0, fontweight="bold", color=NAVY)

    # Verify Panel B text labels neither intersect curves/markers nor touch axes spines
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    bb_lb = lbl_lb.get_window_extent(renderer)
    bb_conj = lbl_conj.get_window_extent(renderer)
    bb_box = lbl_box.get_window_extent(renderer)
    assert not bb_lb.overlaps(bb_conj) and not bb_lb.overlaps(bb_box)
    assert bb_lb.y0 > axB.bbox.y0 + 1.5, f"lbl_lb too close to bottom spine: {bb_lb.y0} vs {axB.bbox.y0}"
    for ln in (line_conj, line_lb):
        path_disp = axB.transData.transform_path(ln.get_path())
        assert not path_disp.intersects_bbox(bb_lb, filled=False), f"curve intersects N(k)>=3k label: {bb_lb}"

    out_png = pathlib.Path(__file__).with_name("hero_graphic.png")
    fig.savefig(out_png, dpi=300, facecolor="white")
    plt.close(fig)

    log_txt = (
        f"hero_graphic.png generated: {fig_w:.2f}in x {fig_h:.2f}in @ 300 DPI "
        f"(ar={inv['aspect_ratio']}, hook_area={inv['hook_area_sq_in']} sq in)\n"
        f"Panel A: 12-entry hooks T, T' with 19,958,400 sequences, 8 minors, fails all k >= 8\n"
        f"Panel B: conj71={conj71}, lb3k={lb3k}, exact_N={exact_n}, tworow_N2={tworow_n}\n"
        f"Panel C: s=4 (k<=6 ok, k>=8 fails), s=5 (S(5)=16, k>=11 fails), s=6 (S(6)=30, k>=24 fails)\n"
    )
    pathlib.Path(__file__).with_name("hero_graphic.out").write_text(log_txt, encoding="utf-8")
    print(log_txt.strip())


if __name__ == "__main__":
    main()
