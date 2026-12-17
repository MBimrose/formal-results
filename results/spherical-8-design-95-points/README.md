# A spherical 8-design with 95 points on the 3-sphere

> **Status: draft, not submitted.** Kernel-checked in Lean 4 with Mathlib. No human has read the
> mathematics of the proof line by line (see "Review status").

## Result

**Theorem.** There is a set of 95 distinct points on the unit sphere S³ ⊂ ℝ⁴ that is a
spherical 8-design: for every real polynomial f in four variables of total degree at most 8, the
average of f over the 95 points equals the average of f over S³ with respect to the surface
measure.

Consequently the least number of points of a spherical 8-design in four dimensions is at most 95.

## Why this is of interest

OEIS A076870 lists the smallest number of points of a spherical t-design in four dimensions for
t = 0, …, 8 as 1, 2, 5, 8, 20, 24, 42, 48, 96, with the comment "Most of these values are just
conjectures". The values come from N. J. A. Sloane, R. H. Hardin and P. Cara, "Spherical designs
in four dimensions", Proc. 2003 IEEE Information Theory Workshop, pp. 253–258. That paper gives
conjectured values of τ4(N), the largest strength of an N-point design in four dimensions, from
extensive numerical searches. It lists τ4(95) = 7 and τ4(96) = 8, and summarises its data as
the conjecture that four-dimensional 8-designs exist *if and only if* N ≥ 96. Its 96-point
8-design is numerical only: the authors say it had "not yet been beautified" (made exact).

The theorem here gives τ4(95) ≥ 8 and a(8) ≤ 95. It contradicts the conjectured value
τ4(95) = 7 and the conjectured statement "8-designs exist if and only if N ≥ 96", and shows that
the value a(8) = 96 of A076870 is not the minimum. It is also a rigorous existence proof of an
8-design in four dimensions with fewer than 100 points; the smallest exact construction in the
2003 paper has 108 points (its Theorem 3 with p = 9).

Structural contrast: the best 95-point configuration in the 2003 table (a 7-design) has a
symmetry group of order 38; the design here is a union of 19 orbits of a cyclic group of order 5.

We do **not** claim that 95 is minimal. The Delsarte–Goethals–Seidel bound gives only N ≥ 55
(see LITERATURE.md). We also cannot exclude that someone found such a design after 2003 without
publishing it where we could find it; see LITERATURE.md for what we searched and what we could not
read.

## The construction

Identify ℝ⁴ with ℂ² by z = x₀ + i x₁, w = x₂ + i x₃, and let ζ = e^{2πi/5}. The group generated
by ρ(z, w) = (ζz, ζw) has order 5 and acts by isometries of S³. The design is

  X = { ρᵏ(sₘ) : 0 ≤ k < 5, 0 ≤ m < 19 }

for 19 "seed" points s₀, …, s₁₈ ∈ S³, so |X| = 95.

**Reduction to finitely many equations.** Write a real polynomial of degree ≤ 8 in z, z̄, w, w̄.
Every monomial zᵃ z̄ᵇ wᶜ w̄ᵈ equals, on S³ (where |w|² = 1 − |z|²), a combination of the
functions

  T(p, q, j) = z^{(p)} w^{(q)} |z|^{2j},   |p| + |q| + 2j ≤ 8,

where z^{(p)} means z^p for p ≥ 0 and z̄^{−p} for p < 0. So it suffices to check the design
identity for these functions.

- Sphere side: the sphere average of T(p, q, j) is 0 unless p = q = 0 (rotate z or w alone by
  a root of unity), and the average of |z|^{2j} is 1/(j + 1) for j ≤ 4.
- Design side: ρ multiplies T(p, q, j) by ζ^{p+q}. If 5 ∤ p + q the orbit sums vanish. If
  5 | p + q the average over X is the average of T(p, q, j) over the 19 seeds.

So X is an 8-design exactly when the seeds satisfy

- 4 radial equations: Σₘ |zₘ|^{2j} = 19/(j + 1) for j = 1, …, 4;
- 24 complex (48 real) "charge" equations Σₘ T(p, q, j)(sₘ) = 0 for the 24 triples
  (p, q, j) with p ≥ 0, (p, q) ≠ (0, 0) and not of the form (0, q < 0), 5 | p + q, and
  |p| + |q| + 2j ≤ 8 (the remaining triples are complex conjugates of these);
- 19 norm equations |zₘ|² + |wₘ|² = 1.

These are 52 moment equations plus 19 norm equations, 71 polynomial equations in the
76 real seed coordinates.

This reduction is fully proved in the file, for all polynomials, not sampled: `changeCoords`
rewrites a real polynomial in x₀, …, x₃ as a complex polynomial in z, z̄, w, w̄ without raising
the total degree (`changeCoords_degree`, `CX_changeCoords`); linearity reduces to monomials
(`D_eq_M_CX`); `monC_apply` and `toric_mul_subPow` reduce monomials to the functions T(p, q, j);
`M_toric_zero` and `M_R` compute the sphere side; `D_toric` the orbit sums; and `charge_list`
proves, by exhausting all (p, q, j) with |p| + |q| + 2j ≤ 8, that every needed triple is in the
list of 24 (or is the conjugate of one). The sphere side uses only that the measure
`volume.toSphere` is finite, nonzero and invariant under the linear isometries used
(`sphereMap_preserving`); the averages are the normalised averages `⨍`, so the total mass
cancels.

**Distinctness.** At c the 19 seeds have |z|² > 1/20 and pairwise differences of |z|² greater
than 1/500; these move by at most 10⁻⁴ between c and w. So different seeds have different |z|²,
and the 5 rotations of one seed differ in z (z ≠ 0 and ζ is a primitive 5th root of unity).
Hence the 95 points are distinct.

**On the sphere.** The 19 norm equations hold exactly at w.

## How exactness is obtained

The seeds are not given in closed form. The proof shows that an exact zero of the 71 equations
exists near a rational point, and then works with that exact zero; no numerical value is ever
treated as exact.

Data in the file (all integers): a rational point c ∈ ℚ⁷⁶ (numerators over 10²⁸), a 71 × 76
matrix A ≈ 10⁷ × (Jacobian of F at c) and a 76 × 71 matrix B ≈ 10⁷ × (a right inverse of
that Jacobian). Write F : ℝ⁷⁶ → ℝ⁷¹ for the 71 polynomial equations, with the sup norm.

The abstract step (`root_of_linearization`, proved in the file from Mathlib's Banach
fixed-point theorem `ContractingWith.exists_fixedPoint'` on a closed ball of a complete space,
via the file's lemma `small_fixed_point`) says: if r > 0 and

1. ‖F(c)‖ ≤ r/2,
2. every row of B has absolute sum ≤ 250,
3. every row of A·B − I has absolute sum ≤ 1/8,
4. ‖(F(u) − F(v)) − A(u − v)‖ ≤ (1/1000)‖u − v‖ whenever ‖u − c‖, ‖v − c‖ ≤ 250 r,

then F has an exact zero w with ‖w − c‖∞ ≤ 250 r. (Proof: G(y) = y − F(c + B y) maps the ball
‖y‖ ≤ r into itself and is a contraction with constant 1/2 by 2–4; its fixed point y gives
w = c + B y.) The file uses r = 10⁻²⁰.

How the hypotheses are verified (each by exact rational or integer arithmetic in the kernel,
`decide +kernel`, then cast to ℝ):

1. `qvalue_bound`: |Fᵢ(c)| ≤ 10⁻²² for each i, evaluated in ℚ; `Fc_bound` transfers it to ℝ.
2. `B_valid` / `B_bound`: integer row sums of |B| ≤ 250 · 10⁷.
3. `AB_valid` / `AB_bound`: each entry of the integer product A·B differs from 10¹⁴·δᵢⱼ by
   at most 10¹⁰, so each entry of A·B − I is ≤ 10⁻⁴ and each row sum ≤ 71 · 10⁻⁴ ≤ 1/8.
4. F(u) − F(v) is written exactly as a matrix of divided differences ("secants") times u − v
   (`F_sub`, from the file's `Poly` expression type with exact `eval`/`slope` lemmas). At
   u = v = c the secant is the Jacobian, which `jac_valid` checks to be within 10⁻⁷ of A/10⁷
   entrywise. Away from c the secant moves by at most 10⁻⁵ (`near_secant`, from a bound
   ≤ 10¹² on a second-order size measure of each polynomial, `second_bound`, and
   |u|, |v| ≤ 2). So each entry of (secant − A) is ≤ 10⁻⁵ + 10⁻⁷ and each row sum over 76
   entries is ≤ 1/1000.

Bridge from the computation to ℝ: `eval_ratCast` and `slope_ratCast` show that evaluating a
`Poly` over ℚ and casting equals evaluating it over ℝ; the `Poly` terms for the 71 equations
are proved equal to the intended real functions (`eval_radius`, `eval_norm`, `eval_charge`).

We found no gap in this chain: every hypothesis of the fixed-point lemma is discharged by a
kernel-checked inequality, and the lemma itself is proved in the file from Mathlib.

## Files

- `Challenge.lean`: the statement (Mathlib only). The definitions `IsSphericalDesign`,
  `minDesignSize`, `S3` and `ev` restate the lefttosolve statement file
  `statements/oeis-a076870.lean` (upstream repository lefttosolve2/open-math-agents) under the
  namespace `SphericalDesign`. Compared theorems: `SphericalDesign.exists_spherical_8_design_card_95`
  and `SphericalDesign.minDesignSize_eight_le_95`.
- `Solution.lean`: the proof (one module, about 1,800 lines).
- `design95.txt`: the 95 points of the **approximate centre** c, rotated, to 30 decimal places.
  Each listed point is within 5 · 10⁻¹⁸ (Euclidean norm) of a point of the exact design.
- `check_design95.py`: an independent check with the Python standard library: it computes the
  average over the listed points of every monomial of degree ≤ 8 (495 monomials) and compares
  it with the exact sphere average ∏(aᵢ − 1)!! / (4 · 6 ⋯ (2 + |a|)). Result: largest
  discrepancy 4.1 · 10⁻³⁰, largest norm defect 1.3 · 10⁻²⁸, minimum distance between points
  0.5158. This checks the numbers, not the proof; the proof is the Lean development.
- `LITERATURE.md`: literature check and novelty verdict.
- `CHECKS.md`: every check run on this package, with times.

## Fidelity of the statement

- Points are elements of `EuclideanSpace ℝ (Fin 4)` and a design is a `Finset`, so the 95 points
  are distinct; `X.card = 95`.
- The sphere average is `⨍ x : S3, … ∂volume.toSphere`, the normalised average for the surface
  measure induced by Lebesgue measure. The normalising constant cancels in an average. The proof
  uses only that this measure is finite, nonzero and invariant under linear isometries.
- Polynomials are `MvPolynomial (Fin 4) ℝ` with `totalDegree ≤ 8`; this is the usual definition
  (equivalently, all harmonic polynomials of degree 1 to 8 have zero average).
- `minDesignSize 8` is an `sInf` over ℕ; the existence theorem shows the set is nonempty, so the
  bound `minDesignSize 8 ≤ 95` is not vacuous.

## Review status

The proof was machine-checked by the Lean kernel. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`; it uses no `sorry` and no `native_decide`. The large finite
checks use `decide +kernel`, which is evaluated by the kernel. No human has read the mathematics
of the proof line by line. The account above was written from the Lean source by the packaging
assistant and checked against the code, not against an independent human derivation.

## Limitations

- 95 is not claimed to be minimal; the only lower bound we know is 55 (Delsarte–Goethals–Seidel)
  and a tight 8-design does not exist, so a(8) ∈ [56, 95] as far as we know.
- The seeds are known only to within 2.5 · 10⁻¹⁸ per coordinate; no closed form or algebraic
  description is given, and the symmetry group of the exact design is not determined (it contains
  the order-5 rotation used in the construction).
- The literature check (LITERATURE.md) could not read every relevant source; novelty is "as far as
  we could establish".
- No human has reviewed the proof line by line (see "Review status").
- The proof relies on large `decide +kernel` computations (rational arithmetic with 28-digit
  numerators); these are checked by the Lean kernel, so they are as trustworthy as the kernel,
  but they make the file slow to check (about 4 minutes on a loaded server).

## AI involvement

The Lean proof was produced by an autonomous multi-agent system of large language models
(served locally under the aliases `grange-1` and `holonyak-2`) designed and operated by the
author, working with the Lean compiler; the numerical certificate (c, A, B) was produced by
that system. The port to Lean v4.37.0 and the module system, and this packaging, were done with
an AI coding assistant.

Author and maintainer: Miles Bimrose.

## Credits

- Statement: OEIS A076870 (N. J. A. Sloane, 2002), from R. H. Hardin and N. J. A. Sloane, and
  N. J. A. Sloane, R. H. Hardin and P. Cara, "Spherical designs in four dimensions" (2003).
- Formal statement: the lefttosolve statement file `statements/oeis-a076870.lean` (upstream
  repository lefttosolve2/open-math-agents).
- Built on Mathlib.
