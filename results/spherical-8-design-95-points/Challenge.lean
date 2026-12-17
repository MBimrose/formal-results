module

public import Mathlib

/-!
# A spherical 8-design with 95 points on the 3-sphere

A finite set `X` of points of the unit sphere `S³ ⊂ ℝ⁴` is a *spherical `t`-design*
(Delsarte, Goethals and Seidel, 1977) if for every real polynomial `f` in the four coordinates
of total degree at most `t`, the average of `f` over `X` equals the average of `f` over `S³`
with respect to the surface measure.

OEIS A076870 lists, for `t = 0, …, 8`, the values `1, 2, 5, 8, 20, 24, 42, 48, 96` as the
smallest number of points of a spherical `t`-design in four dimensions, with the comment "Most
of these values are just conjectures" (R. H. Hardin and N. J. A. Sloane).

This file states that there is a spherical 8-design in four dimensions with exactly 95
distinct points (`exists_spherical_8_design_card_95`), and hence that the least size of such a
design is at most 95 (`minDesignSize_eight_le_95`), so the listed value 96 for `t = 8` is not
the minimum. Nothing is claimed about whether 95 is minimal.

## Definitions

The definitions restate those of the lefttosolve statement file `statements/oeis-a076870.lean`
(upstream repository lefttosolve2/open-math-agents), with the same reading choices:

* points are elements of `EuclideanSpace ℝ (Fin 4)`; a design is a `Finset`, so its points are
  distinct and "`m` points" means `X.card = m`;
* the sphere average uses `MeasureTheory.Measure.toSphere` of the Lebesgue measure; only the
  normalised average `⨍` occurs, so the normalisation of the surface measure does not matter;
* a polynomial is an `MvPolynomial (Fin 4) ℝ` evaluated at the four coordinates, and "degree at
  most `t`" is `totalDegree ≤ t`;
* the only textual change to the definitions is `noncomputable` on `S3`, which Lean v4.37.0
  requires for this `abbrev` in a module; it does not change the meaning;
* the empty set is never a design (for `f = 1` its average is `0 / 0 = 0`, the sphere average
  is `1`).
-/

@[expose] public section

namespace SphericalDesign

open MeasureTheory

/-- The unit sphere `S³` in `ℝ⁴`. -/
noncomputable abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Evaluation of a real polynomial in the four coordinates at a point of `ℝ⁴`. -/
noncomputable def ev (f : MvPolynomial (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  MvPolynomial.eval (fun i => x i) f

/-- `X` is a spherical `t`-design in four dimensions: its points lie on `S³`, and the average
over `X` of every real polynomial of total degree at most `t` equals the average of that
polynomial over `S³` with respect to the surface measure. -/
def IsSphericalDesign (t : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 4))) : Prop :=
  (∀ x ∈ X, ‖x‖ = 1) ∧
    ∀ f : MvPolynomial (Fin 4) ℝ, f.totalDegree ≤ t →
      (∑ x ∈ X, ev f x) / (X.card : ℝ) =
        ⨍ x : S3, ev f (x : EuclideanSpace ℝ (Fin 4)) ∂volume.toSphere

/-- The least number of points of a spherical `t`-design in four dimensions (OEIS A076870).
`sInf` of the empty set is `0` in `ℕ`; the theorem below shows the set is nonempty for `t = 8`. -/
noncomputable def minDesignSize (t : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin 4)), X.card = m ∧ IsSphericalDesign t X}

/-- There is a spherical 8-design in four dimensions with exactly 95 (distinct) points. -/
theorem exists_spherical_8_design_card_95 :
    ∃ X : Finset (EuclideanSpace ℝ (Fin 4)), X.card = 95 ∧ IsSphericalDesign 8 X := by
  sorry

/-- The least size of a spherical 8-design in four dimensions is at most 95; in particular the
value 96 listed for `t = 8` in OEIS A076870 is not the minimum. -/
theorem minDesignSize_eight_le_95 : minDesignSize 8 ≤ 95 := by
  sorry

end SphericalDesign
