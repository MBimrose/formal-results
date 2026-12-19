# Figure captions

One entry per figure, written by the figure scripts (`design-guides/figure-tools/captions.py`). Each entry has a draft caption, the figure's role in the story, everything moved out of the figure, the decisions made, and the check results.

<!-- fig:fig-design95 order=1 -->
## fig-design95: A spherical 8-design with 95 points on S³

**File:** `spherical_8design_95.png` · **Script:** `fig_spherical_8design_95.py` · **Updated:** 2026-12-19

![fig-design95](spherical_8design_95.png)

### Caption (draft)

A spherical 8-design with 95 points on the unit sphere S³ ⊂ ℝ⁴. (a) The 95 points are 19 orbits of the order-5 rotation (z, w) ↦ (ζz, ζw), ζ = e^{2πi/5}. Each orbit lies on one Hopf fibre and is drawn as a ring of its five points around the fibre's image on the Hopf base S²; lighter rings lie on the far hemisphere. Ring radius and the phase of the points around each ring are for display only. (b) Zonal moments A_k = N⁻² Σ_{x,y} U_k(⟨x,y⟩)/(k+1), where U_k is the Chebyshev polynomial of the second kind; a set is a t-design exactly when A_1 = … = A_t = 0. Moments are evaluated in 50-digit arithmetic at the certified rational approximation of Solution.lean (denominator 10²⁸): |A_k| < 10⁻²⁹ for k ≤ 8 (shaded) and A_9 = 0.0169. Dashed line: 1/N, the expected moment for 95 independent uniform points. (c) Smallest known spherical t-designs in ℝ⁴ (black, OEIS A076870; most values are conjectured minima) and the Delsarte–Goethals–Seidel lower bound (gray dashed). Vermillion diamond: this work, N = 95 at t = 8. Inset: the region around t = 8 magnified, where 96 and 95 overlap at the panel's scale.

### Story

```
Fig. 1 — role: main result   question: is there a spherical 8-design on S^3 with fewer than 96 points?
claim: 95 points on 19 Hopf fibres reproduce every sphere average through degree 8
       (|A_k| < 1e-29 for k <= 8; A_9 = 0.017), one point below the 96 listed in OEIS A076870.
assumes: the definition of a spherical t-design (text)   hands on to: minimality of 95 (open)
leaves out: the Lean proof, the contraction argument and residual bounds (text / SI)

Usage: python fig_spherical_8design_95.py <king-lab figure-tools dir> <design.json>
design.json is written by compute.py from the rational seeds in Solution.lean.
```

### Caption must state

- N = 95 points; no replicates (a single exact construction), so no error bars
- A_k definition and the evaluation point (rational center c, 50 digits) stated
- Dashed line in (b) = 1/N random-point expectation; dashed line in (c) = DGS lower bound
- (a) ring radius and point phase are display choices, not data
- OEIS values are mostly conjectural; minimality of 95 is not claimed

### Decisions

- Quick mode; destination unknown, so 180 mm double column at house 9/8 pt
- (a) switched from a stereographic projection of the 19 fibres to the Hopf base: the 19 base points cover S² too densely for any projection pole to keep the fibre circles small (best pole still within 20° of a fibre)
- This work in vermillion in (a) and (c); comparisons black, references gray 0.8 pt
- (c) zoom inset used because 95 and 96 are 1 unit apart on a 0-100 axis
- (b) box 2.5 : 1 (16-entry spectrum); (c) box 3 : 2 (value against design variable)
- PNG only; PDF/SVG not requested

### Checks

- PASS 11.1 text overlap
- PASS 11.8 editorial (no caption text, code labels, status words)
- PASS 11.8 tick count (advisory)
- PASS 11.2 font sizes (print tier: (9, 8) pt)
- PASS 11.2 text inside canvas
- PASS 11.3 no Type 3 fonts
- PASS 11.3 fonts are ['Arial', 'Helvetica', 'Liberation Sans']
- PASS 11.4 PNG >= 300 dpi (got 600); embedded images too
- PASS 11.7 PNG size 180.0 x 104.0 mm (got (180.0, 104.0))
- PASS 11.6 unit spacing (advisory)
<!-- /fig:fig-design95 -->
