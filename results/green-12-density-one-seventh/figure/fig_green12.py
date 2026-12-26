"""Figure for Green's Problem 12 at density at least 1/7. Usage: python fig_green12.py"""
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
THIS, FIRST, REF = "#D55E00", "#0072B2", "0.45"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.spines.left": False, "axes.linewidth": 0.8})
fig, ax = plt.subplots(figsize=(180 / 25.4, 48 / 25.4), layout="constrained")
rows = [("Peng and Wu, 10 Dec 2026", 5 / 13, "5/13", REF),
        ("solved-conjectures project, 12 Dec 2026", 1 / 4, "1/4", FIRST),
        ("G. H. Liu, 16 Dec 2026 (Lean)", 2 / 19, "2/19", FIRST),
        ("this work, 24 Dec 2026 (same as Liu's 1/7)", 1 / 7, "1/7", THIS),
        ("Pullagurla, 26 Dec 2026 (preprint)", 4 / 39, "4/39", REF)]
for k, (name, lo, lab, col) in enumerate(rows):
    y = 2 - k
    ax.plot([lo, 1], [y, y], color=col, lw=5, solid_capstyle="butt")
    ax.text(lo - 0.012, y, lab, ha="right", va="center", color=col)
    ax.text(1.015, y, name, ha="left", va="center", color=col)
ax.axvspan(0, 1 / 7, color="0.92", lw=0)
ax.text(2 / 39, -0.75, "open", ha="center", va="center", color="0.35")
ax.set_xlim(0, 1.55)
ax.set_ylim(-1.1, 2.6)
ax.set_yticks([])
ax.set_xticks([0, 0.2, 0.4, 0.6, 0.8, 1.0])
ax.spines["bottom"].set_bounds(0, 1)
ax.set_xlabel("density α of A, for which the inequality is proved", x=0.32)
fig.savefig(os.path.join(HERE, "green12_density.png"), dpi=300)
