"""Figure for the Erdős 311 upper bound. Usage: python fig_erdos311.py   (reads delta_small.json)"""
import json
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
THIS, FIRST, REF = "#D55E00", "#0072B2", "0.45"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.linewidth": 0.8})
fig, (a, b) = plt.subplots(1, 2, figsize=(180 / 25.4, 74 / 25.4), layout="constrained")

rows = json.load(open(os.path.join(HERE, "delta_small.json")))
N = np.array([r["N"] for r in rows])
y = np.array([r["minus_log_delta"] for r in rows])
lcm = np.array([float(np.log(float(r["lcm"]))) for r in rows])
a.step(N, lcm, where="post", color=REF, lw=1.0)
a.plot(N, y, "o", ms=3, color="black")
a.text(24.5, 26.5, "log lcm(1, …, N)\n(trivial upper limit)", color=REF, ha="right", va="center")
a.text(28.5, 11.2, "exact −log δ(N)", ha="center", va="center")
a.set_xlabel("N")
a.set_ylabel("−log δ(N)")
a.set_xlim(0, 37)
a.set_ylim(0, 36)

x = np.logspace(4, 40, 400)
L = np.log(x)
b.loglog(x, 1 / L, color=REF, lw=1.0, ls=(0, (1, 1.5)))
b.loglog(x, 1 / (L * np.log(L) ** 2), color=THIS, lw=1.8)
b.loglog(x, 1 / L ** 2, color=FIRST, lw=1.2)
b.loglog(x, 1 / (L * np.log(L)) ** 3, color="black", lw=1.2)
xe, Le = 1e23, np.log(1e23)
b.text(xe, 1.35 / Le, "1/log N (for scale)", color=REF, ha="center", va="bottom")
b.text(1e30, 1.5 / (np.log(1e30) * np.log(np.log(1e30)) ** 2), "this work, k = 1:\n1/(log N (log log N)²)", color=THIS, ha="center", va="bottom")
b.text(1e11, 0.16 / np.log(1e11) ** 2, "first level: 1/(log N)²", color=FIRST, ha="left", va="top")
b.text(xe, 9 / (Le * np.log(Le)) ** 3, "Tang 2026: 1/(log N log log N)³", ha="center", va="bottom")
b.set_xlabel("N")
b.set_ylabel("guaranteed −log δ(N) / N,\nup to a constant factor")
b.set_xlim(1e4, 1e40)
for ax, t in ((a, "(a)"), (b, "(b)")):
    ax.set_title(t, loc="left", fontsize=9, fontweight="bold")
fig.savefig(os.path.join(HERE, "erdos311_bounds.png"), dpi=300)
