"""Fig. 1 — role: main result   question: is there a spherical 8-design on S^3 with fewer than 96 points?
claim: 95 points on 19 Hopf fibres reproduce every sphere average through degree 8
       (|A_k| < 1e-29 for k <= 8; A_9 = 0.017), one point below the 96 listed in OEIS A076870.
assumes: the definition of a spherical t-design (text)   hands on to: minimality of 95 (open)
leaves out: the Lean proof, the contraction argument and residual bounds (text / SI)

Usage: python fig_spherical_8design_95.py <king-lab figure-tools dir> <design.json>
design.json is written by compute.py from the rational seeds in Solution.lean.
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
from house_style import set_house_style, figsize_mm, OKABE_ITO, add_panel_labels  # noqa: E402
import matplotlib.pyplot as plt                                                  # noqa: E402
from matplotlib.ticker import MultipleLocator, FormatStrFormatter, FixedLocator  # noqa: E402
from check_figure import run_checks                                              # noqa: E402
from captions import update_captions                                             # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
PNG = os.path.join(HERE, "spherical_8design_95.png")
WIDTH_MM, HEIGHT_MM = 180, 104
sty = set_house_style(WIDTH_MM)

# Encodings: this work in vermillion (benchmark rule), comparisons black, references gray.
THIS_WORK = OKABE_ITO[3]
REF_GRAY, REF_LW, REF_LS = "0.45", 0.8, (0, (4, 2))


def tint(color, a):
    """Opaque equivalent of `color` at opacity `a` over white (no real alpha)."""
    rgb = np.array(plt.matplotlib.colors.to_rgb(color))
    return tuple(a * rgb + (1 - a))


data = json.load(open(sys.argv[2]))
P = np.array(data["points"])                    # 95 x 4; z = x0 + i x1, w = x2 + i x3
A = np.array(data["A"])
N = len(P)
Z = P[:, 0] + 1j * P[:, 1]
W = P[:, 2] + 1j * P[:, 3]

fig, axs = plt.subplot_mosaic([["(a)", "(b)"], ["(a)", "(c)"]],
                              figsize=figsize_mm(WIDTH_MM, HEIGHT_MM),
                              width_ratios=[1.0, 1.0], height_ratios=[0.78, 1.0])
axa, axb, axc = axs["(a)"], axs["(b)"], axs["(c)"]

# ---- (a) Hopf base S^2. Each orbit (zeta^m z, zeta^m w) is one Hopf fibre, which maps to
# the point b = (2 Re z w*, 2 Im z w*, |z|^2 - |w|^2). Drawn as a ring of its 5 points.
B = np.column_stack([2 * (Z * np.conj(W)).real, 2 * (Z * np.conj(W)).imag,
                     np.abs(Z) ** 2 - np.abs(W) ** 2])
elev, azim = np.radians(22), np.radians(-58)
view = np.array([np.cos(elev) * np.cos(azim), np.cos(elev) * np.sin(azim), np.sin(elev)])
right = np.array([-np.sin(azim), np.cos(azim), 0.0])
up = np.cross(view, right)


def screen(X):
    X = np.atleast_2d(X)
    return X @ right, X @ up, X @ view          # depth > 0 faces the viewer


t = np.linspace(0, 2 * np.pi, 400)
GRID = tint("#000000", 0.18)
for lat in np.radians([-60, -30, 0, 30, 60]):
    x, y, d = screen(np.column_stack([np.cos(lat) * np.cos(t), np.cos(lat) * np.sin(t),
                                      np.full_like(t, np.sin(lat))]))
    axa.plot(np.where(d >= 0, x, np.nan), np.where(d >= 0, y, np.nan), color=GRID, lw=0.5, zorder=1)
for lon in np.radians(np.arange(0, 180, 30)):
    x, y, d = screen(np.column_stack([np.cos(t) * np.cos(lon), np.cos(t) * np.sin(lon), np.sin(t)]))
    axa.plot(np.where(d >= 0, x, np.nan), np.where(d >= 0, y, np.nan), color=GRID, lw=0.5, zorder=1)
axa.plot(np.cos(t), np.sin(t), color="k", lw=1.0, zorder=5)

RHO = 0.115                                      # ring radius on S^2 [rad], display only
rings = []
for s in range(0, N, 5):
    b = B[s] / np.linalg.norm(B[s])
    e1 = np.cross([0, 0, 1.0], b)
    e1 = e1 / np.linalg.norm(e1) if np.linalg.norm(e1) > 1e-6 else np.array([1.0, 0, 0])
    e2 = np.cross(b, e1)

    def on_ring(phi, b=b, e1=e1, e2=e2):
        return np.cos(RHO) * b + np.sin(RHO) * (np.cos(phi)[:, None] * e1 + np.sin(phi)[:, None] * e2)

    rings.append((screen(b)[2][0], on_ring(t), on_ring(np.angle(Z[s:s + 5]))))
for depth, ring, dots in sorted(rings, key=lambda r: r[0]):            # back to front
    front = depth >= 0
    c = THIS_WORK if front else tint(THIS_WORK, 0.35)
    edge = "k" if front else tint("#000000", 0.35)
    z0 = 6 if front else 2
    x, y, _ = screen(ring)
    axa.plot(x, y, color=c, lw=1.0, zorder=z0)
    x, y, _ = screen(dots)
    axa.plot(x, y, "o", ms=4, mfc=c, mec=edge, mew=0.5, zorder=z0 + 1)
axa.text(-1.04, -1.04, "Hopf Base $S^2$", ha="left", va="bottom")
axa.set_xlim(-1.06, 1.06)
axa.set_ylim(-1.06, 1.06)
axa.set_aspect("equal")
axa.set_xticks([])
axa.set_yticks([])
axa.set_axis_off()

# ---- (b) zonal moments: zero through degree 8, nonzero from degree 9 (spectrum, 2.5 : 1)
k = np.arange(1, 17)
Ak = A[1:17]
axb.axvspan(0.4, 8.5, color=tint(OKABE_ITO[0], 0.12), lw=0, zorder=0)
axb.axhline(1 / N, color=REF_GRAY, lw=REF_LW, ls=REF_LS, zorder=1)
axb.vlines(k[k > 8], 0, Ak[k > 8], color="k", lw=1.25, zorder=2)
axb.plot(k, Ak, "o", color="k", mec="k", zorder=3)
axb.set_xlim(0.4, 16.6)
axb.set_ylim(-0.0012, 0.0245)
axb.xaxis.set_major_locator(MultipleLocator(4))
axb.xaxis.set_minor_locator(MultipleLocator(1))
axb.xaxis.set_major_formatter(FormatStrFormatter("%.0f"))
axb.yaxis.set_major_locator(MultipleLocator(0.005))
axb.yaxis.set_minor_locator(MultipleLocator(0.0025))
axb.yaxis.set_major_formatter(FormatStrFormatter("%.3f"))
axb.set_xlabel("Harmonic Degree $k$")
axb.set_ylabel("Zonal Moment $A_k$")
axb.text(4.45, 0.0048, "Degrees 1–8 Vanish", ha="center", va="center")
axb.text(0.75, 1 / N + 0.0008, "Random 95 Points", ha="left", va="bottom")
axb.set_box_aspect(1 / 2.5)

# ---- (c) benchmark: smallest known 4-D t-designs, Delsarte bound, this work (3 : 2)
tt = np.arange(0, 9)
oeis = np.array([1, 2, 5, 8, 20, 24, 42, 48, 96])
dgs = np.array([1, 2, 5, 8, 14, 20, 30, 40, 55])   # Delsarte-Goethals-Seidel (1977), d = 4


def draw_c(ax):
    ax.plot(tt, dgs, color=REF_GRAY, lw=REF_LW, ls=REF_LS, zorder=1)
    ax.plot(tt, oeis, "o-", color="k", mec="k", zorder=2)
    ax.plot([8], [95], "D", color=THIS_WORK, mec="k", ms=5.5, zorder=4)


draw_c(axc)
axc.set_xlim(-0.35, 8.35)
axc.set_ylim(-4, 104)
axc.xaxis.set_major_locator(MultipleLocator(2))
axc.xaxis.set_minor_locator(MultipleLocator(1))
axc.xaxis.set_major_formatter(FormatStrFormatter("%.0f"))
axc.yaxis.set_major_locator(MultipleLocator(25))
axc.yaxis.set_minor_locator(MultipleLocator(5))
axc.yaxis.set_major_formatter(FormatStrFormatter("%.0f"))
axc.set_xlabel("Design Strength $t$")
axc.set_ylabel("Number of Points $N$")
axc.text(3.9, 30, "Smallest Known", ha="right", va="center")
axc.text(6.0, 18, "Lower Bound", ha="left", va="center")
axc.set_box_aspect(2 / 3)

# zoom inset on t = 8, where 96 and 95 overlap at the panel's scale (upstream §9)
ins = axc.inset_axes([0.30, 0.60, 0.42, 0.30])
draw_c(ins)
ins.set_xlim(7.12, 8.15)
ins.set_ylim(94.3, 96.7)
ins.set_xticks([])
ins.xaxis.set_minor_locator(plt.NullLocator())
ins.yaxis.set_major_locator(FixedLocator([95, 96]))
ins.yaxis.set_minor_locator(plt.NullLocator())
ins.yaxis.set_major_formatter(FormatStrFormatter("%.0f"))
ins.tick_params(which="both", top=False, bottom=False, right=False)
ins.text(7.88, 96, "OEIS A076870", ha="right", va="center")
ins.text(7.88, 95, "This Work", ha="right", va="center")
zoom = axc.indicate_inset_zoom(ins, edgecolor=REF_GRAY, alpha=1.0)
parts = [zoom.rectangle, *zoom.connectors] if hasattr(zoom, "rectangle") else [zoom[0], *zoom[1]]
for p in parts:
    p.set_linestyle((0, (3, 2)))
    p.set_linewidth(REF_LW)

add_panel_labels(fig, axs)
fig.savefig(PNG)
ok = run_checks(fig, PNG, WIDTH_MM, HEIGHT_MM, raise_on_fail=False)

update_captions(
    os.path.join(HERE, "captions.md"), "fig-design95", png=PNG, script=__file__, order=1,
    title="A spherical 8-design with 95 points on S³",
    caption=(
        "A spherical 8-design with 95 points on the unit sphere S³ ⊂ ℝ⁴. "
        "(a) The 95 points are 19 orbits of the order-5 rotation (z, w) ↦ (ζz, ζw), ζ = e^{2πi/5}. "
        "Each orbit lies on one Hopf fibre and is drawn as a ring of its five points around the "
        "fibre's image on the Hopf base S²; lighter rings lie on the far hemisphere. Ring radius "
        "and the phase of the points around each ring are for display only. "
        "(b) Zonal moments A_k = N⁻² Σ_{x,y} U_k(⟨x,y⟩)/(k+1), where U_k is the Chebyshev "
        "polynomial of the second kind; a set is a t-design exactly when A_1 = … = A_t = 0. "
        "Moments are evaluated in 50-digit arithmetic at the certified rational approximation "
        "of Solution.lean (denominator 10²⁸): |A_k| < 10⁻²⁹ for k ≤ 8 (shaded) and "
        "A_9 = 0.0169. Dashed line: 1/N, the expected moment for 95 independent uniform points. "
        "(c) Smallest known spherical t-designs in ℝ⁴ (black, OEIS A076870; most values are "
        "conjectured minima) and the Delsarte–Goethals–Seidel lower bound (gray dashed). "
        "Vermillion diamond: this work, N = 95 at t = 8. Inset: the region around t = 8 "
        "magnified, where 96 and 95 overlap at the panel's scale."),
    story=__doc__,
    notes=[
        "N = 95 points; no replicates (a single exact construction), so no error bars",
        "A_k definition and the evaluation point (rational center c, 50 digits) stated",
        "Dashed line in (b) = 1/N random-point expectation; dashed line in (c) = DGS lower bound",
        "(a) ring radius and point phase are display choices, not data",
        "OEIS values are mostly conjectural; minimality of 95 is not claimed",
    ],
    decisions=[
        "Quick mode; destination unknown, so 180 mm double column at house 9/8 pt",
        "(a) switched from a stereographic projection of the 19 fibres to the Hopf base: "
        "the 19 base points cover S² too densely for any projection pole to keep the "
        "fibre circles small (best pole still within 20° of a fibre)",
        "This work in vermillion in (a) and (c); comparisons black, references gray 0.8 pt",
        "(c) zoom inset used because 95 and 96 are 1 unit apart on a 0-100 axis",
        "(b) box 2.5 : 1 (16-entry spectrum); (c) box 3 : 2 (value against design variable)",
        "PNG only; PDF/SVG not requested",
    ])
print("checks ok:", ok)
