/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
The statement of `Green12.green_12_of_density_ge_one_seventh` is the statement `Green12.green_12`
of FormalConjectures/GreensOpenProblems/12.lean with one added hypothesis on the density of `A`.
-/
module

public import Mathlib

/-!
# Green's Problem 12 for sets of density at least 1/7

Let `G` be a finite abelian group of order `N` and `A ⊆ G` a set of density `α = |A| / N`.
Problem 12 of Green's list of open problems asks whether there are at least `α ^ 15 * N ^ 10` tuples
`(x₀, …, x₄, y₀, …, y₄)` in `G ^ 10` with `xᵢ + yⱼ ∈ A` whenever `j ∈ {i, i + 1, i + 2}` (indices
modulo 5). The theorem proves this for every `A` with `N ≤ 7 * |A|`, that is, `α ≥ 1/7`.

This is a partial result. The question for sets of density below 1/7 stays open.
-/

@[expose] public section

/-!
Core of the trace power inequalities (first part of the proof: small additive energy).
Everything is for Hermitian matrices over `𝕜 = ℝ` or `ℂ` on a finite index type.
-/

open Finset Matrix
open scoped ComplexOrder

namespace Green12Trace

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- real part of the quadratic form `v* A v` -/
noncomputable def qf (A : Matrix n n 𝕜) (v : n → 𝕜) : ℝ := RCLike.re (star v ⬝ᵥ A *ᵥ v)

/-- squared Euclidean length -/
noncomputable def nsq (v : n → 𝕜) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma star_dot_self (v : n → 𝕜) : star v ⬝ᵥ v = ((nsq v : ℝ) : 𝕜) := by
  simp only [dotProduct, nsq, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast
  rfl

lemma nsq_nonneg (v : n → 𝕜) : 0 ≤ nsq v := Finset.sum_nonneg fun i _ => by positivity

lemma qf_add (A B : Matrix n n 𝕜) (v : n → 𝕜) : qf (A + B) v = qf A v + qf B v := by
  simp only [qf, add_mulVec, dotProduct_add, map_add]

lemma qf_smul (c : ℝ) (A : Matrix n n 𝕜) (v : n → 𝕜) : qf ((c : 𝕜) • A) v = c * qf A v := by
  simp only [qf, smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul]

lemma qf_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) (v : n → 𝕜) : 0 ≤ qf A v :=
  hA.re_dotProduct_nonneg v

section spectral

variable [DecidableEq n]

/-- eigenvector number `j` of a Hermitian matrix, as a function -/
noncomputable def ev {X : Matrix n n 𝕜} (hX : X.IsHermitian) (j : n) : n → 𝕜 :=
  (hX.eigenvectorBasis j).ofLp

variable {X : Matrix n n 𝕜} (hX : X.IsHermitian)

lemma nsq_ev (j : n) : nsq (ev hX j) = 1 := by
  have h1 : ‖hX.eigenvectorBasis j‖ = 1 := hX.eigenvectorBasis.orthonormal.1 j
  have h2 := EuclideanSpace.norm_sq_eq (hX.eigenvectorBasis j)
  rw [h1] at h2
  simpa [nsq, ev] using h2.symm

lemma pow_mulVec_ev (j : n) (k : ℕ) :
    (X ^ k) *ᵥ ev hX j = (((hX.eigenvalues j) ^ k : ℝ) : 𝕜) • ev hX j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul]
    have h := hX.mulVec_eigenvectorBasis j
    change X *ᵥ ev hX j = hX.eigenvalues j • ev hX j at h
    rw [h]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring

lemma qf_pow_ev (j : n) (k : ℕ) : qf (X ^ k) (ev hX j) = (hX.eigenvalues j) ^ k := by
  rw [qf, pow_mulVec_ev, dotProduct_smul, star_dot_self, nsq_ev]
  simp

lemma sum_qf_ev (Z : Matrix n n 𝕜) : ∑ j, qf Z (ev hX j) = RCLike.re Z.trace := by
  set U : Matrix n n 𝕜 := (hX.eigenvectorUnitary : Matrix n n 𝕜) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have h : ∀ j, star (ev hX j) ⬝ᵥ Z *ᵥ ev hX j = (star U * Z * U) j j := by
    intro j
    have hc : ∀ i, U i j = ev hX j i := fun i => hX.eigenvectorUnitary_apply i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, mulVec, Matrix.mul_apply, Pi.star_apply, star_apply, hc]
  simp only [qf, h]
  rw [← map_sum]
  change RCLike.re (trace (star U * Z * U)) = _
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

lemma re_trace_pow (k : ℕ) : RCLike.re (X ^ k).trace = ∑ j, (hX.eigenvalues j) ^ k := by
  rw [← sum_qf_ev hX]
  exact Finset.sum_congr rfl fun j _ => qf_pow_ev hX j k

lemma qf_pow_expand (v : n → 𝕜) (k : ℕ) :
    qf (X ^ k) v = ∑ j, ‖star (ev hX j) ⬝ᵥ v‖ ^ 2 * (hX.eigenvalues j) ^ k := by
  set U : Matrix n n 𝕜 := (hX.eigenvectorUnitary : Matrix n n 𝕜) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hc : ∀ i j, U i j = ev hX j i := fun i j => hX.eigenvectorUnitary_apply i j
  have h1 : X ^ k * U = U * diagonal (fun j => (((hX.eigenvalues j) ^ k : ℝ) : 𝕜)) := by
    ext i j
    have h := congrFun (pow_mulVec_ev hX j k) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, mul_diagonal, hc, mul_comm (ev hX j i), ← h]
    exact Finset.sum_congr rfl fun l _ => by rw [hc]
  have h2 : X ^ k = U * diagonal (fun j => (((hX.eigenvalues j) ^ k : ℝ) : 𝕜)) * star U := by
    rw [← h1, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have h3 : ∀ j, (star U *ᵥ v) j = star (ev hX j) ⬝ᵥ v := by
    intro j
    simp only [mulVec, dotProduct, star_apply, hc, Pi.star_apply]
  have h4 : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [qf, h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h4]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, h3, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_mul, mul_comm]
  norm_cast

lemma nsq_expand (v : n → 𝕜) : ∑ j, ‖star (ev hX j) ⬝ᵥ v‖ ^ 2 = nsq v := by
  have h := qf_pow_expand hX v 0
  simp only [pow_zero, mul_one] at h
  rw [← h, qf, one_mulVec, star_dot_self]
  simp

/-- Jensen in the eigenbasis: `<v,Ev>^k <= <v,E^k v>` for a unit vector `v` and `E >= 0`. -/
theorem qf_pow_le {E : Matrix n n 𝕜} (hE : E.PosSemidef) (v : n → 𝕜) (hv : nsq v = 1) (k : ℕ) :
    (qf E v) ^ k ≤ qf (E ^ k) v := by
  have h1 := qf_pow_expand hE.isHermitian v 1
  simp only [pow_one] at h1
  rw [h1, qf_pow_expand hE.isHermitian v k]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun j _ => by positivity)
    (by rw [nsq_expand, hv]) (fun j _ => hE.eigenvalues_nonneg j) k

include hX in
/-- If `<v,Xv>^k <= <v,Zv>` for every unit vector, then `Tr X^k <= Tr Z`. -/
theorem trace_pow_le_of_qf (Z : Matrix n n 𝕜) (k : ℕ)
    (h : ∀ v : n → 𝕜, nsq v = 1 → (qf X v) ^ k ≤ qf Z v) :
    RCLike.re (X ^ k).trace ≤ RCLike.re Z.trace := by
  rw [re_trace_pow hX, ← sum_qf_ev hX Z]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := qf_pow_ev hX j 1
  simp only [pow_one] at h1
  rw [← h1]
  exact h _ (nsq_ev hX j)

end spectral

section negativePart

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
variable {T E : Matrix n n 𝕜}

lemma neg_eigenvalue_le (hT : T.IsHermitian) (hTE : (T + E).PosSemidef) (j : n) :
    -(hT.eigenvalues j) ≤ qf E (ev hT j) := by
  have h := qf_nonneg hTE (ev hT j)
  have h1 := qf_pow_ev hT j 1
  rw [pow_one, pow_one] at h1
  rw [qf_add, h1] at h
  linarith

/-- **(S3), eigenvalue form.** `T` self-adjoint, `E >= 0`, `-T <= E`. Then the sum of the `k`-th powers of the
negative parts of the eigenvalues of `T` is at most `Tr E^k`. -/
theorem sum_negPart_pow_le (hT : T.IsHermitian) (hE : E.PosSemidef) (hTE : (T + E).PosSemidef) (k : ℕ) :
    ∑ j, (max (-(hT.eigenvalues j)) 0) ^ k ≤ RCLike.re (E ^ k).trace := by
  rw [← sum_qf_ev hT (E ^ k)]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (qf_pow_le hE _ (nsq_ev hT j) k)
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le (neg_eigenvalue_le hT hTE j) (qf_nonneg hE _)) k

/-- **(S3), matrix form.** If `T = P - N` with `P, N >= 0` and `P N = 0` (so `N` is the negative part of `T`)
and `-T <= E`, `E >= 0`, then `Tr N^k <= Tr E^k`. -/
theorem trace_negPart_pow_le {P N : Matrix n n 𝕜} (hN : N.PosSemidef) (hPN : P * N = 0)
    (hT : T = P - N) (hE : E.PosSemidef) (hTE : (T + E).PosSemidef) (k : ℕ) :
    RCLike.re (N ^ k).trace ≤ RCLike.re (E ^ k).trace := by
  rw [re_trace_pow hN.isHermitian, ← sum_qf_ev hN.isHermitian (E ^ k)]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (qf_pow_le hE _ (nsq_ev hN.isHermitian j) k)
  refine pow_le_pow_left₀ (hN.eigenvalues_nonneg j) ?_ k
  set v := ev hN.isHermitian j with hv
  set c := hN.isHermitian.eigenvalues j with hc
  rcases (hN.eigenvalues_nonneg j).eq_or_lt with h0 | h0
  · rw [hc, ← h0]; exact qf_nonneg hE _
  have hNv : N *ᵥ v = ((c : ℝ) : 𝕜) • v := by
    have h := pow_mulVec_ev hN.isHermitian j 1
    simpa using h
  have hPv : P *ᵥ v = 0 := by
    have h1 : P *ᵥ (N *ᵥ v) = 0 := by rw [mulVec_mulVec, hPN, zero_mulVec]
    rw [hNv, mulVec_smul] at h1
    have hc0 : ((c : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
    exact (smul_eq_zero.mp h1).resolve_left hc0
  have h2 := qf_nonneg hTE v
  have h3 : qf T v = -c := by
    rw [qf, hT, sub_mulVec, hPv, hNv, zero_sub, dotProduct_neg, dotProduct_smul, star_dot_self, hv,
      nsq_ev]
    simp
  rw [qf_add, h3] at h2
  linarith

/-- **(S1) and (S3) together.** `T` self-adjoint, `E >= 0`, `-T <= E`, `v` a unit vector with `<v,Tv> >= y >= 0`,
`k` odd. Then `Tr T^k >= y^k - Tr E^k`. -/
theorem le_trace_pow (hT : T.IsHermitian) (hE : E.PosSemidef) (hTE : (T + E).PosSemidef)
    {k : ℕ} (hk : Odd k) {y : ℝ} (hy : 0 ≤ y) (v : n → 𝕜) (hv : nsq v = 1) (hyv : y ≤ qf T v) :
    y ^ k - RCLike.re (E ^ k).trace ≤ RCLike.re (T ^ k).trace := by
  -- some eigenvalue is at least `y`
  obtain ⟨j0, hj0⟩ : ∃ j, y ≤ hT.eigenvalues j := by
    by_contra hcon
    push Not at hcon
    have h1 := qf_pow_expand hT v 1
    simp only [pow_one] at h1
    have h2 : ∑ j, ‖star (ev hT j) ⬝ᵥ v‖ ^ 2 * (y - hT.eigenvalues j) = y - qf T v := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, nsq_expand, hv, h1, one_mul]
    have h3 : ∀ j ∈ Finset.univ, 0 ≤ ‖star (ev hT j) ⬝ᵥ v‖ ^ 2 * (y - hT.eigenvalues j) :=
      fun j _ => mul_nonneg (by positivity) (by linarith [hcon j])
    have h4 : ∑ j, ‖star (ev hT j) ⬝ᵥ v‖ ^ 2 * (y - hT.eigenvalues j) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg h3)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp h4
    have h6 : nsq v = 0 := by
      rw [← nsq_expand hT v]
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases mul_eq_zero.mp (h5 j hj) with h | h
      · exact h
      · linarith [hcon j]
    rw [hv] at h6
    exact one_ne_zero h6
  rw [re_trace_pow hT, ← sum_qf_ev hT (E ^ k), sub_le_iff_le_add, ← Finset.sum_add_distrib]
  have hterm : ∀ j, 0 ≤ (hT.eigenvalues j) ^ k + qf (E ^ k) (ev hT j) := by
    intro j
    have h1 := (hk.pow_le_pow (R := ℝ)).mpr (neg_eigenvalue_le hT hTE j)
    rw [hk.neg_pow] at h1
    linarith [qf_pow_le hE _ (nsq_ev hT j) k]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j0))
  have h1 : 0 ≤ qf (E ^ k) (ev hT j0) := qf_nonneg (hE.pow k) _
  linarith [pow_le_pow_left₀ hy hj0 k]

end negativePart

section gram

variable {𝕜 : Type*} [RCLike 𝕜] {n ι : Type*} [Fintype n] [Fintype ι]

/-- Jensen for weights of total mass at most one. -/
lemma jensen_sub (q x : ι → ℝ) (hq : ∀ p, 0 ≤ q p) (hx : ∀ p, 0 ≤ x p) (hs : ∑ p, q p ≤ 1)
    {k : ℕ} (hk : k ≠ 0) : (∑ p, q p * x p) ^ k ≤ ∑ p, q p * x p ^ k := by
  have h := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Option ι))
    (fun o => o.elim (1 - ∑ p, q p) q) (fun o => o.elim 0 x)
    (by rintro (_ | p) _ <;> simp [hs, hq]) (by simp [Fintype.sum_option])
    (by rintro (_ | p) _ <;> simp [hx]) k
  simpa [Fintype.sum_option, hk] using h

variable [DecidableEq ι]

lemma qf_gram (W : Matrix n ι 𝕜) (r : ι → ℝ) (v : n → 𝕜) :
    qf (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) v = ∑ p, r p * ‖(Wᴴ *ᵥ v) p‖ ^ 2 := by
  have h4 : star v ᵥ* W = star (Wᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, h4]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_mul]
  norm_cast

lemma re_trace_gram (W : Matrix n ι 𝕜) (r : ι → ℝ) :
    RCLike.re (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ).trace = ∑ p, r p * ∑ i, ‖W i p‖ ^ 2 := by
  have h : ∀ i, (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) i i =
      ((∑ p, r p * ‖W i p‖ ^ 2 : ℝ) : 𝕜) := by
    intro i
    rw [Matrix.mul_apply, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_diagonal, conjTranspose_apply, mul_right_comm, RCLike.star_def, RCLike.mul_conj]
    push_cast
    ring
  rw [trace, map_sum]
  simp only [diag_apply, h, RCLike.ofReal_re]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm

lemma gram_posSemidef (W : Matrix n ι 𝕜) (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p) :
    (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ).PosSemidef := by
  refine PosSemidef.mul_mul_conjTranspose_same (PosSemidef.diagonal fun p => ?_) W
  simpa using (RCLike.ofReal_nonneg (K := 𝕜)).mpr (hr p)

variable [DecidableEq n]

/-- **(S7), general weights.** Columns `w_p` of `W`, weights `r_p >= 0`, and numbers `m_p > 0` with
`sum_p |<w_p,v>|^2 / m_p <= |v|^2` for all `v`. Then
`Tr (sum_p r_p |w_p><w_p|)^k <= sum_p (r_p m_p)^k / m_p * |w_p|^2`. -/
theorem trace_gram_pow_le (W : Matrix n ι 𝕜) (r m : ι → ℝ) (hr : ∀ p, 0 ≤ r p) (hm : ∀ p, 0 < m p)
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 / m p ≤ nsq v) {k : ℕ} (hk : k ≠ 0) :
    RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ k).trace ≤
      ∑ p, (r p * m p) ^ k / m p * ∑ i, ‖W i p‖ ^ 2 := by
  rw [← re_trace_gram W (fun p => (r p * m p) ^ k / m p)]
  refine trace_pow_le_of_qf (gram_posSemidef W r hr).isHermitian _ k fun v hv => ?_
  rw [qf_gram, qf_gram]
  have h := jensen_sub (fun p => ‖(Wᴴ *ᵥ v) p‖ ^ 2 / m p) (fun p => r p * m p)
    (fun p => div_nonneg (by positivity) (hm p).le) (fun p => mul_nonneg (hr p) (hm p).le)
    (by rw [← hv]; exact hB v) hk
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have := (hm p).ne'
    field_simp
  · exact Finset.sum_congr rfl fun p _ => by ring

/-- **(S7), constant weight.** If `W W* <= M`, i.e. `sum_p |<w_p,v>|^2 <= M |v|^2` for all `v`, then
`Tr (sum_p r_p |w_p><w_p|)^k <= M^(k-1) sum_p r_p^k |w_p|^2`. -/
theorem trace_gram_pow_le_const (W : Matrix n ι 𝕜) (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p) {M : ℝ} (hM : 0 < M)
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 ≤ M * nsq v) {k : ℕ} (hk : k ≠ 0) :
    RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ k).trace ≤
      M ^ (k - 1) * ∑ p, r p ^ k * ∑ i, ‖W i p‖ ^ 2 := by
  refine (trace_gram_pow_le W r (fun _ => M) hr (fun _ => hM) (fun v => ?_) hk).trans (le_of_eq ?_)
  · rw [← Finset.sum_div, div_le_iff₀ hM, mul_comm]
    exact hB v
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have := hM.ne'
    field_simp
    ring

omit [DecidableEq ι] in
lemma mul_pow_succ_rect [DecidableEq ι] (A : Matrix n ι 𝕜) (B : Matrix ι n 𝕜) (k : ℕ) :
    (A * B) ^ (k + 1) = A * ((B * A) ^ k * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, pow_succ' (B * A) k]
    simp only [Matrix.mul_assoc]

/-- `Tr (AB)^k = Tr (BA)^k` for rectangular matrices, `k >= 1`. -/
lemma trace_mul_pow_comm (A : Matrix n ι 𝕜) (B : Matrix ι n 𝕜) {k : ℕ} (hk : k ≠ 0) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [Nat.succ_eq_add_one]
  rw [mul_pow_succ_rect, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- **(S7) as in the paper.** `0 <= L <= M`, `R = diag(r)` with `r >= 0`, `C = R^(1/2) L R^(1/2)`. Then
`Tr C^k <= M^(k-1) sum_p r_p^k L_pp`. -/
theorem trace_sandwich_pow_le {L : Matrix ι ι 𝕜} (hL : L.PosSemidef) {M : ℝ} (hM : 0 < M)
    (hLM : (((M : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) - L).PosSemidef) (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p)
    {k : ℕ} (hk : k ≠ 0) :
    RCLike.re ((diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) * L * diagonal (fun p => ((√(r p) : ℝ) : 𝕜))) ^ k).trace ≤
      M ^ (k - 1) * ∑ p, r p ^ k * RCLike.re (L p p) := by
  obtain ⟨S, hS, hSL⟩ : ∃ S : Matrix ι ι 𝕜, Sᴴ = S ∧ S * S = L := by
    open scoped MatrixOrder in
    exact ⟨CFC.sqrt L, (CFC.sqrt_nonneg L).posSemidef.isHermitian, CFC.sqrt_mul_sqrt_self L hL.nonneg⟩
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) with hQ
  have hQQ : Q * Q = diagonal (fun p => ((r p : ℝ) : 𝕜)) := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    ext p
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr p)]
  have h1 : Q * L * Q = (Q * S) * (S * Q) := by rw [← hSL]; simp only [Matrix.mul_assoc]
  have h2 : (S * Q) * (Q * S) = S * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Sᴴ := by
    rw [hS, ← hQQ]; simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_pow_comm _ _ hk, h2]
  have hdiag : ∀ p, ∑ i, ‖S i p‖ ^ 2 = RCLike.re (L p p) := by
    intro p
    rw [← hSL, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : S p i = star (S i p) := by
      conv_lhs => rw [← hS]
      rfl
    rw [h3, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  simp only [← hdiag]
  refine trace_gram_pow_le_const S r hr hM (fun v => ?_) hk
  have h4 : ∑ p, ‖(Sᴴ *ᵥ v) p‖ ^ 2 = qf L v := by
    have h5 := qf_gram S (fun _ => 1) v
    simp only [one_mul] at h5
    rw [← h5, hS]
    congr 1
    have : (diagonal (fun _ : ι => ((1 : ℝ) : 𝕜))) = 1 := by simp
    rw [this, Matrix.mul_one, hSL]
  have h6 := qf_nonneg hLM v
  rw [sub_eq_add_neg, qf_add, qf_smul] at h6
  have h7 : qf (-L) v = - qf L v := by simp [qf, neg_mulVec]
  have h8 : qf (1 : Matrix ι ι 𝕜) v = nsq v := by simp [qf, star_dot_self]
  rw [h7, h8] at h6
  rw [h4]
  linarith

end gram

section block

variable {𝕜 : Type*} [RCLike 𝕜]

lemma posSemidef_of_qf {n : Type*} [Fintype n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (h : ∀ v, 0 ≤ qf A v) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hA fun x =>
    RCLike.nonneg_iff.mpr ⟨h x, hA.im_star_dotProduct_mulVec_self x⟩

/-- `X <= Y`, `Y >= 0`, `k` odd (or see `trace_pow_le_of_qf`): `Tr X^k <= Tr Y^k`. -/
theorem trace_pow_mono {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n 𝕜} (hX : X.IsHermitian)
    (hY : Y.PosSemidef) (hXY : ∀ v, qf X v ≤ qf Y v) {k : ℕ} (hk : Odd k) :
    RCLike.re (X ^ k).trace ≤ RCLike.re (Y ^ k).trace :=
  trace_pow_le_of_qf hX _ k fun v hv => (hk.pow_le_pow.mpr (hXY v)).trans (qf_pow_le hY v hv k)

/-- `(x+y)^(k+1) <= (1-t)^(-k) x^(k+1) + t^(-k) y^(k+1)` for `x, y >= 0`, `0 < t < 1`. -/
lemma add_pow_le_weighted {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    (x + y) ^ (k + 1) ≤ ((1 - t) ^ k)⁻¹ * x ^ (k + 1) + (t ^ k)⁻¹ * y ^ (k + 1) := by
  have h2 : 0 < 1 - t := by linarith
  have h := (convexOn_pow (𝕜 := ℝ) (k + 1)).2 (x := x / (1 - t)) (y := y / t)
    (Set.mem_Ici.mpr (div_nonneg hx h2.le)) (Set.mem_Ici.mpr (div_nonneg hy h0.le)) h2.le h0.le (by ring)
  simp only [smul_eq_mul] at h
  have e1 : (1 - t) * (x / (1 - t)) + t * (y / t) = x + y := by field_simp
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  rw [div_pow, div_pow, pow_succ (1 - t), pow_succ t]
  field_simp

/-- Convexity of `X -> Tr X^(k+1)` on `X >= 0`, in the weighted form. -/
theorem trace_add_pow_le {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n 𝕜} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    RCLike.re ((X + Y) ^ (k + 1)).trace ≤
      ((1 - t) ^ k)⁻¹ * RCLike.re (X ^ (k + 1)).trace + (t ^ k)⁻¹ * RCLike.re (Y ^ (k + 1)).trace := by
  have h2 : 0 < 1 - t := by linarith
  have key := trace_pow_le_of_qf (hX.add hY).isHermitian
    (((((1 - t) ^ k)⁻¹ : ℝ) : 𝕜) • X ^ (k + 1) + ((((t ^ k)⁻¹ : ℝ)) : 𝕜) • Y ^ (k + 1)) (k + 1)
    (fun v hv => by
      rw [qf_add, qf_add, qf_smul, qf_smul]
      refine (add_pow_le_weighted (qf_nonneg hX v) (qf_nonneg hY v) h0 h1 k).trans ?_
      gcongr
      · exact qf_pow_le hX v hv _
      · exact qf_pow_le hY v hv _)
  refine key.trans (le_of_eq ?_)
  rw [trace_add, trace_smul, trace_smul, map_add, smul_eq_mul, smul_eq_mul, RCLike.re_ofReal_mul,
    RCLike.re_ofReal_mul]

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

lemma qf_sum {A : Matrix κ κ 𝕜} {b : Matrix κ ι 𝕜} {C : Matrix ι ι 𝕜} (v : κ ⊕ ι → 𝕜) :
    qf (fromBlocks A b bᴴ C) v = qf A (v ∘ Sum.inl) + qf C (v ∘ Sum.inr)
      + 2 * RCLike.re (star (v ∘ Sum.inl) ⬝ᵥ b *ᵥ (v ∘ Sum.inr)) := by
  set x := v ∘ Sum.inl with hx
  set z := v ∘ Sum.inr with hz
  have hv : star v = Sum.elim (star x) (star z) := by
    ext (i | i) <;> rfl
  rw [qf, fromBlocks_mulVec, hv, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
  have h1 : star z ⬝ᵥ bᴴ *ᵥ x = star (star x ⬝ᵥ b *ᵥ z) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [h1]
  simp only [map_add, RCLike.star_def, RCLike.conj_re, qf]
  ring

lemma nsq_sum (v : κ ⊕ ι → 𝕜) : nsq v = nsq (v ∘ Sum.inl) + nsq (v ∘ Sum.inr) := by
  simp [nsq, Fintype.sum_sum_type]

variable [DecidableEq κ] [DecidableEq ι]

lemma qf_diagonal (a : κ → ℝ) (x : κ → 𝕜) :
    qf (diagonal (fun j => ((a j : ℝ) : 𝕜))) x = ∑ j, a j * ‖x j‖ ^ 2 := by
  have h := qf_gram (1 : Matrix κ κ 𝕜) a x
  simpa using h

omit [DecidableEq κ] in
/-- the cross term: `2 Re <x, b z> <= sum_j d_j |x_j|^2 + sum_j |(b z)_j|^2 / d_j`. -/
lemma cross_le (d : κ → ℝ) (hd : ∀ j, 0 < d j) (x w : κ → 𝕜) :
    2 * RCLike.re (star x ⬝ᵥ w) ≤ ∑ j, d j * ‖x j‖ ^ 2 + ∑ j, (d j)⁻¹ * ‖w j‖ ^ 2 := by
  rw [dotProduct, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : RCLike.re (star x j * w j) ≤ ‖x j‖ * ‖w j‖ := by
    refine (RCLike.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  have h2 := hd j
  have h3 : d j * ‖x j‖ ^ 2 + (d j)⁻¹ * ‖w j‖ ^ 2 - 2 * (‖x j‖ * ‖w j‖)
      = (d j)⁻¹ * (d j * ‖x j‖ - ‖w j‖) ^ 2 := by
    field_simp
    ring
  have h4 : 0 ≤ (d j)⁻¹ * (d j * ‖x j‖ - ‖w j‖) ^ 2 := by positivity
  linarith

/-- **Block-diagonal majorant.** `E = [[diag a, b],[b*, C]]` with `a >= 0`, `C >= 0`, `d > 0`:
`E <= diag(a + d) + (C + b* diag(1/d) b)`, hence for odd `k`
`Tr E^k <= sum_j (a_j + d_j)^k + Tr (C + b* diag(1/d) b)^k`. -/
theorem block_trace_pow_le (a d : κ → ℝ) (ha : ∀ j, 0 ≤ a j) (hd : ∀ j, 0 < d j) (b : Matrix κ ι 𝕜)
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {k : ℕ} (hk : Odd k) :
    RCLike.re ((fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ C) ^ k).trace ≤
      ∑ j, (a j + d j) ^ k +
        RCLike.re ((C + bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b) ^ k).trace := by
  have hD : (bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b).PosSemidef := by
    have h := gram_posSemidef bᴴ (fun j => (d j)⁻¹) (fun j => (inv_pos.mpr (hd j)).le)
    rwa [conjTranspose_conjTranspose] at h
  have hdiagH : ∀ c : κ → ℝ, (diagonal (fun j => ((c j : ℝ) : 𝕜))).IsHermitian := by
    intro c
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext j
    simp
  set F : Matrix ι ι 𝕜 := C + bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b with hF
  have hFp : F.PosSemidef := hC.add hD
  set Y : Matrix (κ ⊕ ι) (κ ⊕ ι) 𝕜 :=
    fromBlocks (diagonal (fun j => ((a j + d j : ℝ) : 𝕜))) 0 0 F with hY
  have hYq : ∀ v, qf Y v = ∑ j, (a j + d j) * ‖v (Sum.inl j)‖ ^ 2 + qf F (v ∘ Sum.inr) := by
    intro v
    have h := qf_sum (A := diagonal (fun j => ((a j + d j : ℝ) : 𝕜))) (b := (0 : Matrix κ ι 𝕜)) (C := F) v
    rw [conjTranspose_zero, zero_mulVec, dotProduct_zero, map_zero, mul_zero, add_zero, qf_diagonal] at h
    exact h
  have hYp : Y.PosSemidef := by
    refine posSemidef_of_qf (IsHermitian.fromBlocks (hdiagH _) (by simp) hFp.isHermitian) fun v => ?_
    rw [hYq]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (ha j) (hd j).le) (by positivity))
      (qf_nonneg hFp _)
  have hYt : RCLike.re (Y ^ k).trace = ∑ j, (a j + d j) ^ k + RCLike.re (F ^ k).trace := by
    rw [hY, fromBlocks_diagonal_pow, diagonal_pow, trace, Fintype.sum_sum_type, map_add]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [diag_apply, fromBlocks_apply₁₁, diagonal_apply_eq, Pi.pow_apply]
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← hYt]
  refine trace_pow_mono (IsHermitian.fromBlocks (hdiagH _) rfl hC.isHermitian) hYp (fun v => ?_) hk
  rw [hYq, qf_sum, qf_diagonal, hF, qf_add]
  have h1 := cross_le d hd (v ∘ Sum.inl) (b *ᵥ (v ∘ Sum.inr))
  have h2 := qf_gram bᴴ (fun j => (d j)⁻¹) (v ∘ Sum.inr)
  rw [conjTranspose_conjTranspose] at h2
  rw [h2]
  simp only [Function.comp_apply, add_mul, Finset.sum_add_distrib] at h1 ⊢
  linarith

/-- Bessel's inequality for pairwise orthogonal columns `w_j` with `|w_j|^2 = β_j <= m_j`. -/
lemma bessel_of_diag {n : Type*} [Fintype n] (W : Matrix n κ 𝕜) (β m : κ → ℝ)
    (hW : Wᴴ * W = diagonal (fun j => ((β j : ℝ) : 𝕜))) (hm : ∀ j, 0 < m j) (hβ : ∀ j, β j ≤ m j)
    (v : n → 𝕜) : ∑ j, ‖(Wᴴ *ᵥ v) j‖ ^ 2 / m j ≤ nsq v := by
  set c := Wᴴ *ᵥ v with hc
  set y : κ → 𝕜 := fun j => (((m j)⁻¹ : ℝ) : 𝕜) * c j with hy
  have h0 := nsq_nonneg (v - W *ᵥ y)
  have h1 : ((nsq (v - W *ᵥ y) : ℝ) : 𝕜) = star v ⬝ᵥ v - star c ⬝ᵥ y - star y ⬝ᵥ c
      + star y ⬝ᵥ (Wᴴ * W) *ᵥ y := by
    rw [← star_dot_self, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have e1 : star v ⬝ᵥ W *ᵥ y = star c ⬝ᵥ y := by
      rw [dotProduct_mulVec, hc, star_mulVec, conjTranspose_conjTranspose]
    have e2 : star (W *ᵥ y) ⬝ᵥ v = star y ⬝ᵥ c := by
      rw [star_mulVec, ← dotProduct_mulVec]
    have e3 : star (W *ᵥ y) ⬝ᵥ W *ᵥ y = star y ⬝ᵥ (Wᴴ * W) *ᵥ y := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [e1, e2, e3]
    ring
  have h2 : star c ⬝ᵥ y = ((∑ j, ‖c j‖ ^ 2 / m j : ℝ) : 𝕜) := by
    rw [dotProduct, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, Pi.star_apply]
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
    push_cast
    ring
  have h3 : star y ⬝ᵥ c = ((∑ j, ‖c j‖ ^ 2 / m j : ℝ) : 𝕜) := by
    rw [dotProduct, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal]
    rw [mul_assoc, RCLike.conj_mul]
    push_cast
    ring
  have h4 : star y ⬝ᵥ (Wᴴ * W) *ᵥ y = ((∑ j, β j * (‖c j‖ ^ 2 / m j ^ 2) : ℝ) : 𝕜) := by
    rw [hW, dotProduct, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hy, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal, mulVec_diagonal]
    have : (((m j)⁻¹ : ℝ) : 𝕜) * (starRingEnd 𝕜) (c j) * (((β j : ℝ) : 𝕜) * ((((m j)⁻¹ : ℝ) : 𝕜) * c j))
        = (((m j)⁻¹ : ℝ) : 𝕜) ^ 2 * ((β j : ℝ) : 𝕜) * ((starRingEnd 𝕜) (c j) * c j) := by ring
    rw [this, RCLike.conj_mul]
    push_cast
    ring
  rw [h2, h3, h4, star_dot_self] at h1
  have h5 : nsq (v - W *ᵥ y) = nsq v - ∑ j, ‖c j‖ ^ 2 / m j - ∑ j, ‖c j‖ ^ 2 / m j
      + ∑ j, β j * (‖c j‖ ^ 2 / m j ^ 2) := by exact_mod_cast h1
  have h6 : ∑ j, β j * (‖c j‖ ^ 2 / m j ^ 2) ≤ ∑ j, ‖c j‖ ^ 2 / m j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hmj := hm j
    calc β j * (‖c j‖ ^ 2 / m j ^ 2) ≤ m j * (‖c j‖ ^ 2 / m j ^ 2) := by
          gcongr
          exact hβ j
      _ = ‖c j‖ ^ 2 / m j := by field_simp
  linarith

/-- **The coupled block, final form.** `E = [[diag a, b],[b*, C]]`, `a >= 0`, `C >= 0`, the rows of `b` pairwise
orthogonal with `|b_j|^2 = β_j <= d_j^2`, `d > 0`, `0 < s, t < 1`, `k` even. Then
`Tr E^(k+1) <= (1-s)^(-k) sum a_j^(k+1) + (1-t)^(-k) Tr C^(k+1) + (s^(-k) + t^(-k)) sum d_j^(k+1)`. -/
theorem block_bound (a d β : κ → ℝ) (ha : ∀ j, 0 ≤ a j) (hd : ∀ j, 0 < d j) (b : Matrix κ ι 𝕜)
    (hb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜))) (hβ : ∀ j, β j ≤ d j ^ 2)
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {k : ℕ} (hk : Even k) :
    RCLike.re ((fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ C) ^ (k + 1)).trace ≤
      ((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1) + ((1 - t) ^ k)⁻¹ * RCLike.re (C ^ (k + 1)).trace
        + ((s ^ k)⁻¹ + (t ^ k)⁻¹) * ∑ j, d j ^ (k + 1) := by
  have hD : (bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b).PosSemidef := by
    have h := gram_posSemidef bᴴ (fun j => (d j)⁻¹) (fun j => (inv_pos.mpr (hd j)).le)
    rwa [conjTranspose_conjTranspose] at h
  have h1 := block_trace_pow_le a d ha hd b hC hk.add_one
  have h2 := trace_add_pow_le hC hD ht0 ht1 k
  have h3 : RCLike.re ((bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b) ^ (k + 1)).trace
      ≤ ∑ j, d j ^ (k + 1) := by
    have h := trace_gram_pow_le bᴴ (fun j => (d j)⁻¹) (fun j => d j ^ 2) (fun j => (inv_pos.mpr (hd j)).le)
      (fun j => pow_pos (hd j) 2)
      (bessel_of_diag bᴴ β (fun j => d j ^ 2) (by rw [conjTranspose_conjTranspose]; exact hb)
        (fun j => pow_pos (hd j) 2) hβ) (k := k + 1) (Nat.succ_ne_zero k)
    rw [conjTranspose_conjTranspose] at h
    refine h.trans (Finset.sum_le_sum fun j _ => ?_)
    have h4 : ∑ i, ‖bᴴ i j‖ ^ 2 = β j := by
      have h5 := congrFun (congrFun hb j) j
      rw [Matrix.mul_apply, diagonal_apply_eq] at h5
      have h6 : ((∑ i, ‖bᴴ i j‖ ^ 2 : ℝ) : 𝕜) = ((β j : ℝ) : 𝕜) := by
        rw [← h5, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, norm_star, RCLike.star_def, RCLike.mul_conj]
        push_cast
        ring
      exact_mod_cast h6
    rw [h4]
    have hdj := hd j
    have e : (d j)⁻¹ * d j ^ 2 = d j := by field_simp
    rw [e]
    calc d j ^ (k + 1) / d j ^ 2 * β j ≤ d j ^ (k + 1) / d j ^ 2 * d j ^ 2 := by
          gcongr
          exact hβ j
      _ = d j ^ (k + 1) := by field_simp
  have h5 : ∑ j, (a j + d j) ^ (k + 1) ≤
      ((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1) + (s ^ k)⁻¹ * ∑ j, d j ^ (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => add_pow_le_weighted (ha j) (hd j).le hs0 hs1 k
  have h6 : (t ^ k)⁻¹ * RCLike.re ((bᴴ * diagonal (fun j => (((d j)⁻¹ : ℝ) : 𝕜)) * b) ^ (k + 1)).trace
      ≤ (t ^ k)⁻¹ * ∑ j, d j ^ (k + 1) := by gcongr
  rw [add_mul]
  linarith

end block

section combined

variable {𝕜 : Type*} [RCLike 𝕜] {n κ ι : Type*} [Fintype n] [Fintype κ] [Fintype ι]
  [DecidableEq n] [DecidableEq κ] [DecidableEq ι]

/-- `Tr (sum_j |e_j><e_j| + sum_p r_p |w_p><w_p|)^(k+1)` for pairwise orthogonal `e_j` with `|e_j|^2 = a_j`,
pairwise orthogonal couplings with `sum_p r_p |<w_p,e_j>|^2 = β_j <= d_j^2`, and `W W* <= M`. -/
theorem majorant_trace_le (e : Matrix n κ 𝕜) (W : Matrix n ι 𝕜) (r : ι → ℝ) (a d β : κ → ℝ)
    (hr : ∀ p, 0 ≤ r p) (hd : ∀ j, 0 < d j)
    (he : eᴴ * e = diagonal (fun j => ((a j : ℝ) : 𝕜)))
    (hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) * e = diagonal (fun j => ((β j : ℝ) : 𝕜)))
    (hβ : ∀ j, β j ≤ d j ^ 2) {M : ℝ} (hM : 0 < M)
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 ≤ M * nsq v)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) {k : ℕ} (hk : Even k) :
    RCLike.re ((e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ (k + 1)).trace ≤
      ((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1)
        + ((1 - t) ^ k)⁻¹ * (M ^ k * ∑ p, r p ^ (k + 1) * ∑ i, ‖W i p‖ ^ 2)
        + ((s ^ k)⁻¹ + (t ^ k)⁻¹) * ∑ j, d j ^ (k + 1) := by
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, diagonal_conjTranspose]
    congr 1
    ext p
    simp
  have hQQ : Q * Q = diagonal (fun p => ((r p : ℝ) : 𝕜)) := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    ext p
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr p)]
  set V : Matrix n ι 𝕜 := W * Q with hV
  have hVV : V * Vᴴ = W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ := by
    rw [hV, conjTranspose_mul, hQH, ← hQQ]
    simp only [Matrix.mul_assoc]
  set b : Matrix κ ι 𝕜 := eᴴ * V with hb
  have hbH : bᴴ = Vᴴ * e := by rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hbb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜)) := by
    rw [← hc, ← hVV, hbH, hb]
    simp only [Matrix.mul_assoc]
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    have h1 : (eᴴ * e).PosSemidef := posSemidef_conjTranspose_mul_self e
    have h2 := h1.diag_nonneg (i := j)
    rw [he, diagonal_apply_eq] at h2
    exact (RCLike.ofReal_nonneg (K := 𝕜)).mp h2
  -- pass to the Gram matrix of the columns
  have h1 : e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ = fromCols e V * (fromCols e V)ᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hVV]
  have h2 : (fromCols e V)ᴴ * fromCols e V =
      fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ (Vᴴ * V) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, he, hbH]
  have h3 : RCLike.re ((Vᴴ * V) ^ (k + 1)).trace ≤ M ^ k * ∑ p, r p ^ (k + 1) * ∑ i, ‖W i p‖ ^ 2 := by
    rw [trace_mul_pow_comm _ _ (Nat.succ_ne_zero k), hVV]
    exact trace_gram_pow_le_const W r hr hM hB (Nat.succ_ne_zero k)
  rw [h1, trace_mul_pow_comm _ _ (Nat.succ_ne_zero k), h2]
  refine (block_bound a d β ha hd b hbb hβ (posSemidef_conjTranspose_mul_self V) hs0 hs1 ht0 ht1 hk).trans ?_
  have h4 : 0 ≤ ((1 - t) ^ k)⁻¹ := by
    have : 0 < 1 - t := by linarith
    positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  linarith

/-- **All matrix steps of part S in one statement** ((S1), (S3), (S6), (S7); used with `k = 4`).
`T` self-adjoint, `v` a unit vector with `<v,Tv> >= y >= 0`, and
`-T <= sum_j |e_j><e_j| + sum_p r_p |w_p><w_p|` with the hypotheses of `majorant_trace_le`. -/
theorem small_x_trace_bound {T : Matrix n n 𝕜} (hT : T.IsHermitian)
    (e : Matrix n κ 𝕜) (W : Matrix n ι 𝕜) (r : ι → ℝ) (a d β : κ → ℝ)
    (hTE : (T + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ)).PosSemidef)
    (hr : ∀ p, 0 ≤ r p) (hd : ∀ j, 0 < d j)
    (he : eᴴ * e = diagonal (fun j => ((a j : ℝ) : 𝕜)))
    (hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) * e = diagonal (fun j => ((β j : ℝ) : 𝕜)))
    (hβ : ∀ j, β j ≤ d j ^ 2) {M : ℝ} (hM : 0 < M)
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 ≤ M * nsq v)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) {k : ℕ} (hk : Even k)
    {y : ℝ} (hy : 0 ≤ y) (v : n → 𝕜) (hv : nsq v = 1) (hyv : y ≤ qf T v) :
    y ^ (k + 1) - (((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1)
        + ((1 - t) ^ k)⁻¹ * (M ^ k * ∑ p, r p ^ (k + 1) * ∑ i, ‖W i p‖ ^ 2)
        + ((s ^ k)⁻¹ + (t ^ k)⁻¹) * ∑ j, d j ^ (k + 1)) ≤ RCLike.re (T ^ (k + 1)).trace := by
  have hE : (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ).PosSemidef :=
    (posSemidef_self_mul_conjTranspose e).add (gram_posSemidef W r hr)
  have h1 := le_trace_pow hT hE hTE hk.add_one hy v hv hyv
  have h2 := majorant_trace_le e W r a d β hr hd he hc hβ hM hB hs0 hs1 ht0 ht1 hk
  linarith

end combined

section chars

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fourier coefficient `f^(χ) = E f conj(χ)` -/
noncomputable def fh (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  (∑ g, (f g : ℂ) * χ (-g)) / (Fintype.card G : ℂ)

lemma card_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma star_char (χ : AddChar G ℂ) (g : G) : star (χ g) = χ (-g) := (AddChar.map_neg_eq_conj χ g).symm

lemma fh_neg (f : G → ℝ) (χ : AddChar G ℂ) : fh f (-χ) = star (fh f χ) := by
  rw [fh, fh, star_div₀, star_sum, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [star_mul', star_char, AddChar.neg_apply]
  simp

lemma norm_fh_neg (f : G → ℝ) (χ : AddChar G ℂ) : ‖fh f (-χ)‖ = ‖fh f χ‖ := by
  rw [fh_neg, norm_star]

lemma fh_zero {f : G → ℝ} (hmean : ∑ g, f g = Fintype.card G) : fh f 0 = 1 := by
  have h : (∑ g, (f g : ℂ)) = (Fintype.card G : ℂ) := by exact_mod_cast hmean
  simp only [fh, AddChar.zero_apply, mul_one, h]
  exact div_self card_ne

lemma fourier_inv [DecidableEq G] (f : G → ℝ) (g : G) : (f g : ℂ) = ∑ χ, fh f χ * χ g := by
  have h1 : ∀ χ : AddChar G ℂ, fh f χ * χ g = (∑ a, (f a : ℂ) * χ (g - a)) / (Fintype.card G : ℂ) := by
    intro χ
    rw [fh, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    abel
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm, eq_div_iff card_ne]
  have h2 : ∀ a, ∑ χ : AddChar G ℂ, (f a : ℂ) * χ (g - a) = if a = g then (f a : ℂ) * Fintype.card G else 0 := by
    intro a
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    by_cases h : a = g
    · simp [h]
    · have : g - a ≠ 0 := fun h' => h (sub_eq_zero.mp h').symm
      simp [h, this]
  simp only [h2]
  simp

lemma sum_two (f : G → ℝ) (α β : AddChar G ℂ) :
    ∑ p : G × G, (f (p.1 + p.2) : ℂ) * (α p.1 * β p.2) =
      (∑ u, (α - β) u) * ∑ g, (f g : ℂ) * β g := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft (-u)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.coe_addLeft, add_neg_cancel_left, AddChar.map_add_eq_mul, AddChar.sub_apply]
  ring

/-- the function `√f(u+v)/N · α(u) β(v)` on `G × G` -/
noncomputable def ph (f : G → ℝ) (α β : AddChar G ℂ) (p : G × G) : ℂ :=
  ((√(f (p.1 + p.2)) / Fintype.card G : ℝ) : ℂ) * (α p.1 * β p.2)

lemma ph_mul {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (α β α' β' : AddChar G ℂ) :
    star (ph f α β) ⬝ᵥ ph f α' β' =
      (∑ u, ((α' - α) - (β' - β)) u) * (∑ g, (f g : ℂ) * (β' - β) g) / (Fintype.card G : ℂ) ^ 2 := by
  rw [← sum_two, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ((√(f (p.1 + p.2)) : ℝ) : ℂ) * ((√(f (p.1 + p.2)) : ℝ) : ℂ) = (f (p.1 + p.2) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h0 _)]
  simp only [ph, Pi.star_apply, star_mul', star_char, AddChar.sub_apply]
  rw [← h1]
  have h2 : star ((√(f (p.1 + p.2)) / Fintype.card G : ℝ) : ℂ) = ((√(f (p.1 + p.2)) / Fintype.card G : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [h2]
  push_cast
  ring

lemma ph_eq {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {α β α' β' : AddChar G ℂ} (h : α' - α = β' - β) :
    star (ph f α β) ⬝ᵥ ph f α' β' = fh f (α - α') := by
  classical
  rw [ph_mul h0, h, sub_self, AddChar.sum_eq_ite, if_pos rfl, fh]
  have h1 : ∀ g, (β' - β) g = (α - α') (-g) := by
    intro g
    rw [← h, ← AddChar.neg_apply, neg_sub]
  simp only [h1]
  have := card_ne (G := G)
  field_simp

lemma ph_ne {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {α β α' β' : AddChar G ℂ} (h : α' - α ≠ β' - β) :
    star (ph f α β) ⬝ᵥ ph f α' β' = 0 := by
  classical
  rw [ph_mul h0, AddChar.sum_eq_ite, if_neg (sub_ne_zero.mpr h), zero_mul, zero_div]

/-- the phase of `f^(χ)`, with value 1 where `f^(χ) = 0` -/
noncomputable def eps (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  open Classical in if fh f χ = 0 then 1 else fh f χ / (‖fh f χ‖ : ℂ)

lemma eps_norm (f : G → ℝ) (χ : AddChar G ℂ) : ‖eps f χ‖ = 1 := by
  unfold eps
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

lemma eps_mul (f : G → ℝ) (χ : AddChar G ℂ) : (‖fh f χ‖ : ℂ) * eps f χ = fh f χ := by
  unfold eps
  split_ifs with h
  · simp [h]
  · have : (‖fh f χ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

lemma eps_neg (f : G → ℝ) (χ : AddChar G ℂ) : eps f (-χ) = star (eps f χ) := by
  unfold eps
  rw [fh_neg]
  by_cases h : fh f χ = 0
  · simp [h]
  · have h' : star (fh f χ) ≠ 0 := star_ne_zero.mpr h
    rw [if_neg h, if_neg h', norm_star, star_div₀]
    congr 1
    exact (Complex.conj_ofReal _).symm

lemma eps_star_mul (f : G → ℝ) (χ : AddChar G ℂ) : star (eps f χ) * eps f χ = 1 := by
  rw [Complex.star_def, Complex.conj_mul', eps_norm]
  simp

end chars

section columns

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma ip_expand {I : Type*} [Fintype I] (a b a' b' : I → ℂ) (c c' k k' : ℂ) :
    star (k • (a - c • b)) ⬝ᵥ (k' • (a' - c' • b')) =
      star k * k' * (star a ⬝ᵥ a' - c' * (star a ⬝ᵥ b') - star c * (star b ⬝ᵥ a')
        + star c * c' * (star b ⬝ᵥ b')) := by
  simp only [star_smul, star_sub, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]
  ring

lemma ip_expand_left {I : Type*} [Fintype I] (a b F : I → ℂ) (c k : ℂ) :
    star (k • (a - c • b)) ⬝ᵥ F = star k * (star a ⬝ᵥ F - star c * (star b ⬝ᵥ F)) := by
  simp only [star_smul, star_sub, smul_dotProduct, sub_dotProduct, smul_eq_mul]

/-- column of the zero pair `{(ρ,0),(0,-ρ)}` -/
noncomputable def zc (f : G → ℝ) (ρ : AddChar G ℂ) : G × G → ℂ :=
  ((√(‖fh f ρ‖ / 2) : ℝ) : ℂ) • (ph f ρ 0 - star (eps f ρ) • ph f 0 (-ρ))

/-- column of the pair `{(α,β),(-β,-α)}` -/
noncomputable def wc (f : G → ℝ) (α β : AddChar G ℂ) : G × G → ℂ :=
  (1 / 2 : ℂ) • (ph f α β - star (eps f α * eps f β) • ph f (-β) (-α))

lemma sqrt_half_mul (f : G → ℝ) (ρ : AddChar G ℂ) :
    star ((√(‖fh f ρ‖ / 2) : ℝ) : ℂ) * ((√(‖fh f ρ‖ / 2) : ℝ) : ℂ) = ((‖fh f ρ‖ / 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]

lemma zc_self {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) (ρ : AddChar G ℂ) :
    star (zc f ρ) ⬝ᵥ zc f ρ = ((‖fh f ρ‖ * (1 - ‖fh f ρ‖) : ℝ) : ℂ) := by
  rw [zc, ip_expand, ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel),
    sqrt_half_mul]
  simp only [sub_self, sub_zero, zero_sub, fh_zero hmean, fh_neg, star_star]
  have h1 := eps_star_mul f ρ
  have h2 : star (fh f ρ) = (‖fh f ρ‖ : ℂ) * star (eps f ρ) := by
    conv_lhs => rw [← eps_mul f ρ, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have h3 : star (eps f ρ) * fh f ρ = (‖fh f ρ‖ : ℂ) := by
    conv_lhs => rw [← eps_mul f ρ, mul_left_comm, h1, mul_one]
  have h4 : eps f ρ * star (fh f ρ) = (‖fh f ρ‖ : ℂ) := by
    rw [h2, mul_left_comm, mul_comm (eps f ρ), h1, mul_one]
  rw [h3, h4, mul_comm (eps f ρ), h1]
  push_cast
  ring

lemma zc_ne {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {ρ σ : AddChar G ℂ} (h : ρ ≠ σ) :
    star (zc f ρ) ⬝ᵥ zc f σ = 0 := by
  have h' : σ - ρ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [zc, zc, ip_expand, ph_ne h0, ph_ne h0, ph_ne h0, ph_ne h0]
  · ring
  · intro e; apply h'; rw [sub_self] at e; rw [eq_comm] at e
    have : σ - ρ = -(-σ - -ρ) := by abel
    rw [this, e, neg_zero]
  · intro e; apply h'
    have : σ - ρ = (σ - 0) - (0 - -ρ) := by abel
    rw [this, e, sub_self]
  · intro e; apply h'
    have : σ - ρ = (0 - ρ) - (-σ - 0) := by abel
    rw [this, e, sub_self]
  · intro e; apply h'
    have : σ - ρ = (σ - ρ) - (0 - 0) := by abel
    rw [this, e, sub_self]

lemma wc_zc_ne {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {α β σ : AddChar G ℂ} (h : α - β ≠ σ) :
    star (wc f α β) ⬝ᵥ zc f σ = 0 := by
  have h' : α - β - σ ≠ 0 := sub_ne_zero.mpr h
  rw [wc, zc, ip_expand, ph_ne h0, ph_ne h0, ph_ne h0, ph_ne h0]
  · ring
  · intro e; apply h'
    have : α - β - σ = (-σ - -α) - (0 - -β) := by abel
    rw [this, e, sub_self]
  · intro e; apply h'
    have : α - β - σ = (0 - -α) - (σ - -β) := by abel
    rw [this, e, sub_self]
  · intro e; apply h'
    have : α - β - σ = (-σ - β) - (0 - α) := by abel
    rw [this, e, sub_self]
  · intro e; apply h'
    have : α - β - σ = (0 - β) - (σ - α) := by abel
    rw [this, e, sub_self]

/-- (S5): the coupling of a pair with the zero pair of its block. -/
lemma wc_zc {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (α β : AddChar G ℂ) :
    star (wc f α β) ⬝ᵥ zc f (α - β) =
      (1 / 2 : ℂ) * ((√(‖fh f (α - β)‖ / 2) : ℝ) : ℂ) * (((‖fh f β‖ - ‖fh f α‖ : ℝ) : ℂ) *
        (eps f β + star (eps f (α - β)) * eps f α)) := by
  rw [wc, zc, ip_expand, ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel)]
  have e1 : α - (α - β) = β := by abel
  have e2 : -β - (α - β) = -α := by abel
  rw [e1, e2, sub_zero, sub_zero, fh_neg, fh_neg]
  have h2 : ∀ χ, star (fh f χ) = (‖fh f χ‖ : ℂ) * star (eps f χ) := by
    intro χ
    conv_lhs => rw [← eps_mul f χ, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have ha := eps_star_mul f α
  have hb := eps_star_mul f β
  have hA := (eps_mul f α).symm
  have hB := (eps_mul f β).symm
  rw [h2 α, h2 β, star_star]
  have e3 : star (1 / 2 : ℂ) = 1 / 2 := by
    simp
  rw [e3]
  push_cast
  linear_combination (1 / 2 : ℂ) * ((√(‖fh f (α - β)‖ / 2) : ℝ) : ℂ) *
    (hB - star (eps f (α - β)) * hA - eps f β * (‖fh f α‖ : ℂ) * ha
      + eps f α * star (eps f (α - β)) * (‖fh f β‖ : ℂ) * hb)

lemma wc_zc_sq_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (α β : AddChar G ℂ) :
    ‖star (wc f α β) ⬝ᵥ zc f (α - β)‖ ^ 2 ≤ ‖fh f (α - β)‖ / 2 * (‖fh f β‖ - ‖fh f α‖) ^ 2 := by
  rw [wc_zc h0]
  have h1 : ‖eps f β + star (eps f (α - β)) * eps f α‖ ≤ 2 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star, eps_norm, eps_norm, eps_norm]
    norm_num
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have h2 : ‖eps f β + star (eps f (α - β)) * eps f α‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [h3]
  have h4 : 0 ≤ ‖fh f (α - β)‖ / 2 * (‖fh f β‖ - ‖fh f α‖) ^ 2 := by positivity
  nlinarith

lemma wc_neg (f : G → ℝ) (α : AddChar G ℂ) : wc f α (-α) = 0 := by
  rw [wc, eps_neg, neg_neg, star_mul', star_star, eps_star_mul, one_smul, sub_self, smul_zero]

lemma nsq_wc_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) (α β : AddChar G ℂ) :
    nsq (wc f α β) ≤ (1 + ‖fh f (α + β)‖) / 2 := by
  have h : ((nsq (wc f α β) : ℝ) : ℂ) = (1 / 2 : ℂ) - (1 / 4 : ℂ) *
      (star (eps f α * eps f β) * fh f (α + β) + star (star (eps f α * eps f β) * fh f (α + β))) := by
    have h1 := star_dot_self (𝕜 := ℂ) (wc f α β)
    rw [show ((nsq (wc f α β) : ℝ) : ℂ) = star (wc f α β) ⬝ᵥ wc f α β from h1.symm]
    rw [wc, ip_expand, ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel), ph_eq h0 (by abel)]
    have e1 : α - -β = α + β := by abel
    have e2 : -β - α = -(α + β) := by abel
    rw [sub_self, sub_self, fh_zero hmean, e1, e2, fh_neg]
    have ha := eps_star_mul f α
    have hb := eps_star_mul f β
    have e3 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [e3]
    simp only [star_mul', star_star]
    linear_combination (1 / 4 : ℂ) * (star (eps f β) * eps f β) * ha + (1 / 4 : ℂ) * hb
  have h2 : nsq (wc f α β) = 1 / 2 - 1 / 2 * (star (eps f α * eps f β) * fh f (α + β)).re := by
    have h3 := congrArg Complex.re h
    rw [Complex.ofReal_re] at h3
    rw [h3, Complex.star_def]
    simp
    ring
  have h4 : -‖fh f (α + β)‖ ≤ (star (eps f α * eps f β) * fh f (α + β)).re := by
    have h5 := Complex.abs_re_le_norm (star (eps f α * eps f β) * fh f (α + β))
    rw [norm_mul, norm_star, norm_mul, eps_norm, eps_norm, one_mul, one_mul] at h5
    exact (abs_le.mp h5).1
  linarith

end columns

section operator

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- the rung operator of `f`, symmetrised: `√μ(p) f(u+v') f(u'+v) √μ(p')` with `μ(u,v) = f(u+v)/N^2` -/
noncomputable def TR (f : G → ℝ) : Matrix (G × G) (G × G) ℝ := Matrix.of fun p q =>
  √(f (p.1 + p.2)) / Fintype.card G * (f (p.1 + q.2) * f (q.1 + p.2)) *
    (√(f (q.1 + q.2)) / Fintype.card G)

/-- the same over `ℂ` -/
noncomputable def TC (f : G → ℝ) : Matrix (G × G) (G × G) ℂ := (TR f).map Complex.ofRealHom

lemma TC_apply (f : G → ℝ) (p q : G × G) : TC f p q =
    ((√(f (p.1 + p.2)) / Fintype.card G : ℝ) : ℂ) * ((f (p.1 + q.2) : ℂ) * (f (q.1 + p.2) : ℂ)) *
      ((√(f (q.1 + q.2)) / Fintype.card G : ℝ) : ℂ) := by
  simp only [TC, TR, map_apply, of_apply, Complex.ofRealHom_eq_coe]
  push_cast
  ring

lemma TC_herm (f : G → ℝ) : (TC f).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, TC_apply, TC_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

lemma TC_eq [DecidableEq G] (f : G → ℝ) : TC f =
    ∑ α : AddChar G ℂ, ∑ β : AddChar G ℂ,
      vecMulVec ((fh f α * fh f β) • ph f α β) (star (ph f (-β) (-α))) := by
  ext p q
  rw [TC_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [fourier_inv f (p.1 + q.2), fourier_inv f (q.1 + p.2), Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 : star (ph f (-β) (-α) q) = ((√(f (q.1 + q.2)) / Fintype.card G : ℝ) : ℂ) * (β q.1 * α q.2) := by
    rw [ph, star_mul', star_mul', star_char, star_char, AddChar.neg_apply, AddChar.neg_apply, neg_neg,
      neg_neg, Complex.star_def, Complex.conj_ofReal]
  rw [h1, ph, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- quadratic form of the rung operator on the Fourier side -/
lemma qf_TC [DecidableEq G] (f : G → ℝ) (F : G × G → ℂ) : qf (TC f) F =
    ∑ α : AddChar G ℂ, ∑ β : AddChar G ℂ, (fh f α * fh f β *
      (star (star (ph f α β) ⬝ᵥ F) * (star (ph f (-β) (-α)) ⬝ᵥ F))).re := by
  rw [qf, TC_eq, Matrix.sum_mulVec, dotProduct_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [vecMulVec_mulVec]
  have h1 : star (star (ph f α β) ⬝ᵥ F) = star F ⬝ᵥ ph f α β := by
    rw [star_dotProduct, star_star]
  rw [h1]
  change (star F ⬝ᵥ _).re = _
  congr 1
  rw [op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma pair_nonneg {s : ℝ} (hs : 0 ≤ s) (a b : ℂ) : 0 ≤ s * (star a * b).re + s * (1 / 4 * ‖a - b‖ ^ 2) := by
  have h : (star a * b).re + 1 / 4 * ‖a - b‖ ^ 2 = 1 / 4 * ‖a + b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  rw [← mul_add, h]
  positivity

/-- `|f^(χ)|` for `χ ≠ 0`, and `0` for `χ = 0` -/
noncomputable def sz (f : G → ℝ) (χ : AddChar G ℂ) : ℝ :=
  open Classical in if χ = 0 then 0 else ‖fh f χ‖

lemma sz_nonneg (f : G → ℝ) (χ : AddChar G ℂ) : 0 ≤ sz f χ := by
  unfold sz; split_ifs <;> positivity

lemma wc_dot (f : G → ℝ) (α β : AddChar G ℂ) (F : G × G → ℂ) :
    ‖star (wc f α β) ⬝ᵥ F‖ ^ 2 =
      1 / 4 * ‖star (ph f α β) ⬝ᵥ F - eps f α * eps f β * (star (ph f (-β) (-α)) ⬝ᵥ F)‖ ^ 2 := by
  rw [wc, ip_expand_left, norm_mul, mul_pow, star_star]
  congr 1
  norm_num

lemma zc_dot (f : G → ℝ) (ρ : AddChar G ℂ) (F : G × G → ℂ) :
    ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 =
      ‖fh f ρ‖ / 2 * ‖star (ph f ρ 0) ⬝ᵥ F - eps f ρ * (star (ph f 0 (-ρ)) ⬝ᵥ F)‖ ^ 2 := by
  rw [zc, ip_expand_left, norm_mul, mul_pow, star_star, norm_star, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by positivity)]

/-- (S2): `T + E >= 0` for the majorant `E` made of the zero pairs and the other pairs. -/
lemma T_add_E_nonneg [DecidableEq G] {f : G → ℝ} (hmean : ∑ g, f g = Fintype.card G) (F : G × G → ℂ) :
    0 ≤ qf (TC f) F + (∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1)
      + ∑ p : AddChar G ℂ × AddChar G ℂ, sz f p.1 * sz f p.2 * ‖star (wc f p.1 p.2) ⬝ᵥ F‖ ^ 2) := by
  classical
  set A : AddChar G ℂ → AddChar G ℂ → ℂ := fun α β => star (ph f α β) ⬝ᵥ F with hA
  set P : AddChar G ℂ → AddChar G ℂ → ℝ := fun α β =>
    ‖fh f α‖ * ‖fh f β‖ * (1 / 4 * ‖A α β - eps f α * eps f β * A (-β) (-α)‖ ^ 2) with hP
  have e0 : eps f 0 = 1 := by
    have h := eps_mul f 0
    rw [fh_zero hmean] at h
    simpa using h
  have n0 : ‖fh f 0‖ = 1 := by rw [fh_zero hmean, norm_one]
  -- the full sum over all pairs
  have h1 : 0 ≤ qf (TC f) F + ∑ α, ∑ β, P α β := by
    rw [qf_TC, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun β _ => ?_
    have h2 := pair_nonneg (s := ‖fh f α‖ * ‖fh f β‖) (by positivity) (A α β) (eps f α * eps f β * A (-β) (-α))
    refine h2.trans (le_of_eq ?_)
    congr 1
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    rw [← eps_mul f α, ← eps_mul f β]
    simp only [eps_mul]
    have ha := eps_mul f α
    have hb := eps_mul f β
    linear_combination (star (A α β) * A (-β) (-α)) * ((‖fh f β‖ : ℂ) * eps f β * ha + fh f α * hb)
  -- split off the pairs with a zero entry
  have hP00 : P 0 0 = 0 := by simp [hP, e0]
  have hsplit : ∀ α β, P α β = sz f α * sz f β * ‖star (wc f α β) ⬝ᵥ F‖ ^ 2
      + (if β = 0 then P α 0 else 0) + (if α = 0 then P 0 β else 0) := by
    intro α β
    rw [wc_dot]
    by_cases ha : α = 0
    · by_cases hb : β = 0
      · subst ha; subst hb; simp [sz, hP00]
      · subst ha; simp [sz, hb]
    · by_cases hb : β = 0
      · subst hb; simp [sz, ha]
      · simp [sz, ha, hb, hP, hA]
  have hneg : ∀ ρ, P 0 (-ρ) = P ρ 0 := by
    intro ρ
    simp only [hP, e0, n0, norm_fh_neg, neg_neg, neg_zero, one_mul, mul_one, eps_neg]
    congr 2
    have h3 : A 0 (-ρ) - star (eps f ρ) * A ρ 0 = -star (eps f ρ) * (A ρ 0 - eps f ρ * A 0 (-ρ)) := by
      linear_combination (-A 0 (-ρ)) * eps_star_mul f ρ
    rw [h3, norm_mul, norm_neg, norm_star, eps_norm, one_mul]
  have hz : ∀ ρ, P ρ 0 + P ρ 0 = ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1) := by
    intro ρ
    by_cases h : ρ = 0
    · subst h; simp [hP00]
    · rw [if_neg h, zc_dot]
      simp only [hP, hA, e0, n0, neg_zero, mul_one]
      ring
  have h4 : ∑ α, ∑ β, P α β = ∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1)
      + ∑ p : AddChar G ℂ × AddChar G ℂ, sz f p.1 * sz f p.2 * ‖star (wc f p.1 p.2) ⬝ᵥ F‖ ^ 2 := by
    have h5 : ∑ α, ∑ β, P α β = ∑ α, ∑ β, sz f α * sz f β * ‖star (wc f α β) ⬝ᵥ F‖ ^ 2
        + ∑ α, P α 0 + ∑ β, P 0 β := by
      have h6 : ∀ α β, P α β = sz f α * sz f β * ‖star (wc f α β) ⬝ᵥ F‖ ^ 2
          + (if β = 0 then P α 0 else 0) + (if α = 0 then P 0 β else 0) := hsplit
      calc ∑ α, ∑ β, P α β = ∑ α, ∑ β, (sz f α * sz f β * ‖star (wc f α β) ⬝ᵥ F‖ ^ 2
          + (if β = 0 then P α 0 else 0) + (if α = 0 then P 0 β else 0)) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => h6 α β
        _ = _ := ?_
      simp only [Finset.sum_add_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (0 : AddChar G ℂ) (fun _ => P α 0), if_pos (Finset.mem_univ _)]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_ite_eq' Finset.univ (0 : AddChar G ℂ) (fun _ => P 0 β), if_pos (Finset.mem_univ _)]
    rw [h5, Fintype.sum_prod_type, ← Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun β => P 0 β)]
    simp only [Equiv.neg_apply, hneg, ← hz, Finset.sum_add_distrib]
    ring
  rw [← h4]
  exact h1

/-- Bessel for all characters of `G × G`. -/
lemma ph_bessel {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {M : ℝ} (hM : ∀ g, f g ≤ M) (F : G × G → ℂ) :
    ∑ p : AddChar G ℂ × AddChar G ℂ, ‖star (ph f p.1 p.2) ⬝ᵥ F‖ ^ 2 ≤ M * nsq F := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set X : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ := Matrix.of fun p a => a.1 p.1 * a.2 p.2 with hX
  have hXX : Xᴴ * X = diagonal (fun _ => ((N ^ 2 : ℝ) : ℂ)) := by
    ext a b
    rw [Matrix.mul_apply]
    have h1 : ∑ p, Xᴴ a p * X p b = (∑ u, (b.1 - a.1) u) * ∑ v, (b.2 - a.2) v := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [hX, conjTranspose_apply, of_apply, star_mul', star_char, AddChar.sub_apply]
      ring
    rw [h1, AddChar.sum_eq_ite, AddChar.sum_eq_ite]
    by_cases hab : a = b
    · subst hab
      simp only [sub_self, if_true, diagonal_apply_eq, hN]
      push_cast
      ring
    · rw [diagonal_apply_ne _ hab]
      have : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hab (Prod.ext (sub_eq_zero.mp hcon.1).symm (sub_eq_zero.mp hcon.2).symm)
      rcases this with h | h <;> simp [h]
  set v : G × G → ℂ := fun p => ((√(f (p.1 + p.2)) / N : ℝ) : ℂ) * F p with hv
  have h2 := bessel_of_diag X (fun _ => N ^ 2) (fun _ => N ^ 2) hXX (fun _ => by positivity) (fun _ => le_rfl) v
  have h3 : ∀ a : AddChar G ℂ × AddChar G ℂ, (Xᴴ *ᵥ v) a = star (ph f a.1 a.2) ⬝ᵥ F := by
    intro a
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hX, hv, ph, conjTranspose_apply, of_apply, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, hN]
    ring
  simp only [h3] at h2
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at h2
  refine h2.trans ?_
  have h4 : nsq v * N ^ 2 = ∑ p : G × G, f (p.1 + p.2) * ‖F p‖ ^ 2 := by
    rw [nsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt (h0 _)]
    field_simp
  rw [h4, nsq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => by gcongr; exact hM _

/-- Bessel for the columns of the pairs: `W W* <= M`. -/
lemma wc_bessel {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) {M : ℝ} (hM : ∀ g, f g ≤ M) (F : G × G → ℂ) :
    ∑ p : AddChar G ℂ × AddChar G ℂ, ‖star (wc f p.1 p.2) ⬝ᵥ F‖ ^ 2 ≤ M * nsq F := by
  refine le_trans ?_ (ph_bessel h0 hM F)
  let e : AddChar G ℂ × AddChar G ℂ ≃ AddChar G ℂ × AddChar G ℂ :=
    ⟨fun p => (-p.2, -p.1), fun p => (-p.2, -p.1), fun p => by simp, fun p => by simp⟩
  have h1 : ∀ p : AddChar G ℂ × AddChar G ℂ, ‖star (wc f p.1 p.2) ⬝ᵥ F‖ ^ 2 ≤
      1 / 2 * ‖star (ph f p.1 p.2) ⬝ᵥ F‖ ^ 2 + 1 / 2 * ‖star (ph f (e p).1 (e p).2) ⬝ᵥ F‖ ^ 2 := by
    intro p
    rw [wc_dot]
    set a := star (ph f p.1 p.2) ⬝ᵥ F
    set b := star (ph f (-p.2) (-p.1)) ⬝ᵥ F
    change _ ≤ 1 / 2 * ‖a‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2
    have h2 : ‖a - eps f p.1 * eps f p.2 * b‖ ≤ ‖a‖ + ‖b‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, eps_norm, eps_norm, one_mul, one_mul]
    have h3 : ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Equiv.sum_comp e (fun p => ‖star (ph f p.1 p.2) ⬝ᵥ F‖ ^ 2)]
  ring

end operator

section bridge

/-! Three declarations of the second part, needed here. -/

/-- coordinates of a function on `Fin 5`, in the order in which `trace` lists them -/
def fin5Equiv (I : Type*) : (Fin 5 → I) ≃ I × I × I × I × I where
  toFun p := (p 0, p 4, p 3, p 2, p 1)
  invFun t := ![t.1, t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.2.1]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem trace_pow_five {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) :
    trace (T ^ 5) = ∑ p : Fin 5 → I, ∏ i : Fin 5, T (p i) (p (i + 1)) := by
  have e5 : T ^ 5 = T * T * T * T * T := by simp only [pow_succ, pow_zero, one_mul]
  rw [e5, ← Equiv.sum_comp (fin5Equiv I).symm]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p4 _ =>
    Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p1 _ => ?_
  rw [Fin.prod_univ_five]
  rfl

theorem trace_eq_kt5 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : X → Y → ℝ) (n : ℝ) :
    trace (((Matrix.of fun p q : X × Y => W p.1 q.2 * W q.1 p.2) *
        diagonal (fun p : X × Y => W p.1 p.2 / n)) ^ 5) =
      (∑ x : Fin 5 → X, ∑ y : Fin 5 → Y,
        ∏ i : Fin 5, (W (x i) (y i) * W (x i) (y (i + 1)) * W (x i) (y (i + 2)))) / n ^ 5 := by
  rw [trace_pow_five, ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin 5) (fun _ => X) (fun _ => Y)).symm,
    Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.addRight (1 : Fin 5)) (Equiv.refl Y)).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.of_apply, Fin.prod_univ_five, show (0 : Fin 5) + 1 = 1 from rfl,
    show (1 : Fin 5) + 1 = 2 from rfl, show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
    show (4 : Fin 5) + 1 = 0 from rfl, show (0 : Fin 5) + 2 = 2 from rfl,
    show (1 : Fin 5) + 2 = 3 from rfl, show (2 : Fin 5) + 2 = 4 from rfl, show (3 : Fin 5) + 2 = 0 from rfl,
    show (4 : Fin 5) + 2 = 1 from rfl, Equiv.arrowProdEquivProdArrow, Equiv.arrowCongr, Equiv.coe_fn_symm_mk,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp, id, Equiv.coe_addRight]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- normalised weighted count of the 15 constraints of Green 12 (same text as in Density5.lean) -/
noncomputable def t5 (f : G → ℝ) : ℝ :=
  (∑ x : Fin 5 → G, ∑ y : Fin 5 → G,
    ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) /
      (Fintype.card G : ℝ) ^ 10

/-- normalised weighted count of four-cycles (same text as in Density5.lean) -/
noncomputable def c4 (f : G → ℝ) : ℝ :=
  (∑ u : G, ∑ v : G, ∑ u' : G, ∑ v' : G,
    f (u + v) * f (u + v') * f (u' + v) * f (u' + v')) / (Fintype.card G : ℝ) ^ 4

/-- `Tr T^5 = t5 f` -/
lemma re_trace_TC [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) :
    RCLike.re ((TC f) ^ (4 + 1)).trace = t5 f := by
  set D : Matrix (G × G) (G × G) ℝ := diagonal (fun p => √(f (p.1 + p.2)) / Fintype.card G) with hD
  set K : Matrix (G × G) (G × G) ℝ := Matrix.of fun p q => f (p.1 + q.2) * f (q.1 + p.2) with hK
  have h1 : TR f = D * (K * D) := by
    ext p q
    simp only [TR, hD, hK, diagonal_mul, mul_diagonal, of_apply]
    ring
  have h2 : (K * D) * D = K * diagonal (fun p : G × G => f (p.1 + p.2) / (Fintype.card G : ℝ) ^ 2) := by
    rw [Matrix.mul_assoc, hD, diagonal_mul_diagonal]
    congr 2
    ext p
    rw [div_mul_div_comm, Real.mul_self_sqrt (h0 _), sq]
  have h3 : ((TC f) ^ (4 + 1)).trace = (((TR f) ^ 5).trace : ℂ) := by
    rw [TC, ← Matrix.map_pow, ← AddMonoidHom.map_trace]
    rfl
  rw [h3]
  change (((TR f ^ 5).trace : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re, h1, trace_mul_pow_comm _ _ (by norm_num), h2]
  have h4 := trace_eq_kt5 (fun u v : G => f (u + v)) ((Fintype.card G : ℝ) ^ 2)
  rw [hK, h4, t5, ← pow_mul]

lemma nsq_v0 {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) :
    nsq (ph f 0 0) = 1 := by
  have h1 := star_dot_self (𝕜 := ℂ) (ph f 0 0)
  rw [ph_eq h0 rfl, sub_self, fh_zero hmean] at h1
  have h2 : ((nsq (ph f 0 0) : ℝ) : ℂ) = 1 := h1.symm
  exact_mod_cast h2

lemma v0_dot {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (α β : AddChar G ℂ) :
    star (ph f α β) ⬝ᵥ ph f 0 0 = open Classical in if α = β then fh f α else 0 := by
  split_ifs with h
  · subst h
    rw [ph_eq h0 rfl, sub_zero]
  · refine ph_ne h0 fun e => h ?_
    rw [zero_sub, zero_sub] at e
    exact neg_injective e

/-- `<1,T1> = c4 f` -/
lemma qf_v0 {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) : qf (TC f) (ph f 0 0) = c4 f := by
  have h1 : star (ph f 0 0) ⬝ᵥ TC f *ᵥ ph f 0 0 = ((c4 f : ℝ) : ℂ) := by
    rw [c4, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_div, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [TC_apply]
    simp only [Pi.star_apply, ph, AddChar.zero_apply, mul_one, Complex.star_def, Complex.conj_ofReal]
    have a1 : ((√(f (u + v)) : ℝ) : ℂ) * ((√(f (u + v)) : ℝ) : ℂ) = (f (u + v) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h0 _)]
    have a2 : ((√(f (u' + v')) : ℝ) : ℂ) * ((√(f (u' + v')) : ℝ) : ℂ) = (f (u' + v') : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h0 _)]
    push_cast
    rw [← a1, ← a2]
    ring
  rw [qf, h1]
  exact Complex.ofReal_re _

/-- `c4 f = sum |f^|^4` -/
lemma c4_fourier [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) : c4 f = ∑ χ, ‖fh f χ‖ ^ 4 := by
  classical
  rw [← qf_v0 h0, qf_TC]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α]
  · rw [v0_dot h0, v0_dot h0, if_pos rfl, if_pos rfl, fh_neg]
    have h1 : fh f α * fh f α * (star (fh f α) * star (fh f α)) = ((‖fh f α‖ ^ 4 : ℝ) : ℂ) := by
      have h2 : fh f α * star (fh f α) = ((‖fh f α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      calc fh f α * fh f α * (star (fh f α) * star (fh f α))
          = (fh f α * star (fh f α)) * (fh f α * star (fh f α)) := by ring
        _ = _ := by rw [h2]; push_cast; ring
    rw [h1, Complex.ofReal_re]
  · intro β _ hβ
    rw [v0_dot h0 α β, if_neg (Ne.symm hβ)]
    simp
  · simp

lemma sum_sz4 [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) :
    c4 f = 1 + ∑ χ, sz f χ ^ 4 := by
  classical
  rw [c4_fourier h0]
  have h1 : ∀ χ, ‖fh f χ‖ ^ 4 = (if χ = 0 then 1 else 0) + sz f χ ^ 4 := by
    intro χ
    by_cases h : χ = 0
    · subst h; simp [sz, fh_zero hmean]
    · simp [sz, h]
  simp only [h1, Finset.sum_add_distrib]
  simp

/-- Parseval, the half that is needed: `sum_{χ ≠ 0} |f^|^2 <= M - 1` -/
lemma sum_sz2 {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) {M : ℝ}
    (hM : ∀ g, f g ≤ M) : ∑ χ, sz f χ ^ 2 ≤ M - 1 := by
  classical
  have h1 := ph_bessel h0 hM (ph f 0 0)
  rw [nsq_v0 h0 hmean, mul_one, Fintype.sum_prod_type] at h1
  have h2 : ∑ χ, ‖fh f χ‖ ^ 2 ≤ M := by
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) h1
    refine le_trans ?_ (Finset.single_le_sum (fun β _ => by positivity) (Finset.mem_univ α))
    rw [v0_dot h0, if_pos rfl]
  have h3 : ∀ χ, ‖fh f χ‖ ^ 2 = (if χ = 0 then 1 else 0) + sz f χ ^ 2 := by
    intro χ
    by_cases h : χ = 0
    · subst h; simp [sz, fh_zero hmean]
    · simp [sz, h]
  simp only [h3, Finset.sum_add_distrib] at h2
  simp at h2
  linarith

end bridge

section final

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `a b (b-a)^2 <= (4/27)(a^4+b^4)`, the form of `t(1-t)^2 <= 4/27` that is summed. -/
lemma coupling_scalar (a b : ℝ) : a * b * (b - a) ^ 2 ≤ 4 / 27 * (a ^ 4 + b ^ 4) := by
  nlinarith [sq_nonneg ((a - b) ^ 2 - 11 / 8 * (a * b)), sq_nonneg (a * b)]

/-- (S5) summed over a block: `B_ρ <= (4/27) x s_ρ`. -/
lemma coupling_sum_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (ρ : AddChar G ℂ) :
    ∑ p : AddChar G ℂ × AddChar G ℂ, sz f p.1 * sz f p.2 * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ‖ ^ 2 ≤
      4 / 27 * (∑ χ, sz f χ ^ 4) * ‖fh f ρ‖ := by
  classical
  have h1 : ∀ p : AddChar G ℂ × AddChar G ℂ, sz f p.1 * sz f p.2 * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ‖ ^ 2 ≤
      ‖fh f ρ‖ / 2 * (4 / 27) * ((if p.2 = p.1 - ρ then sz f p.1 ^ 4 else 0)
        + (if p.1 = ρ + p.2 then sz f p.2 ^ 4 else 0)) := by
    rintro ⟨α, β⟩
    by_cases h : α - β = ρ
    · have e1 : β = α - ρ := by rw [← h]; abel
      have e2 : α = ρ + β := by rw [← h]; abel
      simp only [if_pos e1, if_pos e2]
      have h2 := wc_zc_sq_le h0 α β
      rw [h] at h2
      by_cases ha : α = 0
      · have : sz f α = 0 := by simp [sz, ha]
        rw [this]
        have := sz_nonneg f β
        simp only [zero_mul]
        positivity
      by_cases hb : β = 0
      · have : sz f β = 0 := by simp [sz, hb]
        rw [this]
        have := sz_nonneg f α
        simp only [mul_zero, zero_mul]
        positivity
      have sa : sz f α = ‖fh f α‖ := by simp [sz, ha]
      have sb : sz f β = ‖fh f β‖ := by simp [sz, hb]
      rw [← sa, ← sb] at h2
      have h3 := coupling_scalar (sz f α) (sz f β)
      have h4 : 0 ≤ sz f α * sz f β := mul_nonneg (sz_nonneg f α) (sz_nonneg f β)
      have h5 : 0 ≤ ‖fh f ρ‖ / 2 := by positivity
      calc sz f α * sz f β * ‖star (wc f α β) ⬝ᵥ zc f ρ‖ ^ 2
          ≤ sz f α * sz f β * (‖fh f ρ‖ / 2 * (sz f β - sz f α) ^ 2) := mul_le_mul_of_nonneg_left h2 h4
        _ = ‖fh f ρ‖ / 2 * (sz f α * sz f β * (sz f β - sz f α) ^ 2) := by ring
        _ ≤ ‖fh f ρ‖ / 2 * (4 / 27 * (sz f α ^ 4 + sz f β ^ 4)) := mul_le_mul_of_nonneg_left h3 h5
        _ = _ := by ring
    · rw [wc_zc_ne h0 h]
      have := sz_nonneg f α
      have := sz_nonneg f β
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h2 : ∑ p : AddChar G ℂ × AddChar G ℂ, (if p.2 = p.1 - ρ then sz f p.1 ^ 4 else 0) = ∑ χ, sz f χ ^ 4 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
  have h3 : ∑ p : AddChar G ℂ × AddChar G ℂ, (if p.1 = ρ + p.2 then sz f p.2 ^ 4 else 0) = ∑ χ, sz f χ ^ 4 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp
  rw [h2, h3]
  ring

/-- (S7), the sum over pairs: `sum_p r_p^5 L_pp <= (1+S)/2 * C * x` when `|f^| <= S` off the trivial character
and `t (x - t^2) <= C` for all `t >= 0`. -/
lemma pair_sum_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G) {S C : ℝ}
    (hS : ∀ χ, sz f χ ≤ S) (hC : ∀ t : ℝ, 0 ≤ t → t * ((∑ χ, sz f χ ^ 4) - t ^ 2) ≤ C) :
    ∑ p : AddChar G ℂ × AddChar G ℂ, (sz f p.1 * sz f p.2) ^ 5 * nsq (wc f p.1 p.2) ≤
      (1 + S) / 2 * (C * ∑ χ, sz f χ ^ 4) := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have hS0 : 0 ≤ S := (sz_nonneg f 0).trans (hS 0)
  have h1 : ∀ p : AddChar G ℂ × AddChar G ℂ, (sz f p.1 * sz f p.2) ^ 5 * nsq (wc f p.1 p.2) ≤
      (1 + S) / 2 * ((sz f p.1 * sz f p.2) ^ 5 - (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0)) := by
    rintro ⟨α, β⟩
    have h4 : 0 ≤ (sz f α * sz f β) ^ 5 := pow_nonneg (mul_nonneg (sz_nonneg f α) (sz_nonneg f β)) 5
    by_cases h : β = -α
    · subst h
      simp [wc_neg, nsq]
    · simp only [if_neg h, sub_zero]
      have h2 : α + β ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_right e)
      have h3 : ‖fh f (α + β)‖ ≤ S := by
        have := hS (α + β)
        rwa [sz, if_neg h2] at this
      have h5 := nsq_wc_le h0 hmean α β
      calc (sz f α * sz f β) ^ 5 * nsq (wc f α β) ≤ (sz f α * sz f β) ^ 5 * ((1 + S) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) h4
        _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ p : AddChar G ℂ × AddChar G ℂ, (sz f p.1 * sz f p.2) ^ 5 = (∑ χ, sz f χ ^ 5) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h3 : ∑ p : AddChar G ℂ × AddChar G ℂ, (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0) =
      ∑ χ, sz f χ ^ 10 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : sz f (-α) = sz f α := by simp [sz, norm_fh_neg]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, this]
    ring
  have h4 : (∑ χ, sz f χ ^ 5) ^ 2 ≤ x * ∑ χ, sz f χ ^ 6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ)) (fun χ => sz f χ ^ 2)
      (fun χ => sz f χ ^ 3)
    have e1 : ∀ χ, sz f χ ^ 2 * sz f χ ^ 3 = sz f χ ^ 5 := fun χ => by ring
    have e2 : ∀ χ, (sz f χ ^ 2) ^ 2 = sz f χ ^ 4 := fun χ => by ring
    have e3 : ∀ χ, (sz f χ ^ 3) ^ 2 = sz f χ ^ 6 := fun χ => by ring
    simpa only [e1, e2, e3] using h
  rw [h2, h3]
  calc (∑ χ, sz f χ ^ 5) ^ 2 - ∑ χ, sz f χ ^ 10 ≤ x * ∑ χ, sz f χ ^ 6 - ∑ χ, sz f χ ^ 10 := by linarith
    _ = ∑ χ, sz f χ ^ 4 * (sz f χ ^ 2 * (x - (sz f χ ^ 2) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun χ _ => by ring
    _ ≤ ∑ χ, sz f χ ^ 4 * C := by
        refine Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (hC _ (by positivity)) ?_
        exact pow_nonneg (sz_nonneg f χ) 4
    _ = C * x := by rw [← Finset.sum_mul, mul_comm]

/-- `s (1-s)^5 <= 5^5/6^6` -/
lemma zero_pair_scalar {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (s * (1 - s)) ^ 5 ≤ 3125 / 46656 * s ^ 4 := by
  have h : 3125 / 46656 - s * (1 - s) ^ 5 = ((1 - s) - 5 / 6) ^ 2 *
      ((1 - s) ^ 4 + 2 / 3 * (1 - s) ^ 3 + 5 / 12 * (1 - s) ^ 2 + 25 / 108 * (1 - s) + 125 / 1296) := by ring
  have h2 : 0 ≤ 1 - s := by linarith
  have h3 : 0 ≤ 3125 / 46656 - s * (1 - s) ^ 5 := by rw [h]; positivity
  have h4 : (s * (1 - s)) ^ 5 = s ^ 4 * (s * (1 - s) ^ 5) := by ring
  rw [h4, mul_comm (3125 / 46656 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Part S before the numbers.** `x = c4 f - 1`, `q >= sum_{χ ≠ 0} |f^|^2`, `|f^| <= S`, `t (x - t^2) <= C`,
`(4/27) x S <= D^2`. -/
theorem small_x_general [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ g, f g ≤ M) {S C D : ℝ} (hS : ∀ χ, sz f χ ≤ S) (hS1 : S ≤ 1)
    (hC : ∀ t : ℝ, 0 ≤ t → t * ((∑ χ, sz f χ ^ 4) - t ^ 2) ≤ C) (hD0 : 0 ≤ D)
    (hD : 4 / 27 * (∑ χ, sz f χ ^ 4) * S ≤ D ^ 2)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 + ∑ χ, sz f χ ^ 4) ^ 5
      - (((1 - s) ^ 4)⁻¹ * (3125 / 46656 * ∑ χ, sz f χ ^ 4)
        + ((1 - t) ^ 4)⁻¹ * (M ^ 4 * ((1 + S) / 2 * (C * ∑ χ, sz f χ ^ 4)))
        + ((s ^ 4)⁻¹ + (t ^ 4)⁻¹) * ((4 / 27 * ∑ χ, sz f χ ^ 4) ^ 2 * D * (M - 1))) ≤ t5 f := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  let κ := {ρ : AddChar G ℂ // ρ ≠ 0 ∧ fh f ρ ≠ 0}
  have hsκ : ∀ ρ : κ, sz f ρ.1 = ‖fh f ρ.1‖ := fun ρ => by simp [sz, ρ.2.1]
  have hsκ0 : ∀ ρ : κ, 0 < sz f ρ.1 := fun ρ => by rw [hsκ]; exact norm_pos_iff.mpr ρ.2.2
  let e : Matrix (G × G) κ ℂ := Matrix.of fun p ρ => zc f ρ.1 p
  let W : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ := Matrix.of fun p a => wc f a.1 a.2 p
  let r : AddChar G ℂ × AddChar G ℂ → ℝ := fun p => sz f p.1 * sz f p.2
  have hr : ∀ p, 0 ≤ r p := fun p => mul_nonneg (sz_nonneg f _) (sz_nonneg f _)
  have heF : ∀ (F : G × G → ℂ) (ρ : κ), (eᴴ *ᵥ F) ρ = star (zc f ρ.1) ⬝ᵥ F := fun F ρ => rfl
  have hWF : ∀ (F : G × G → ℂ) (p), (Wᴴ *ᵥ F) p = star (wc f p.1 p.2) ⬝ᵥ F := fun F p => rfl
  let a : κ → ℝ := fun ρ => sz f ρ.1 * (1 - sz f ρ.1)
  let β : κ → ℝ := fun ρ => ∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2
  let d : κ → ℝ := fun ρ => √(4 / 27 * x * sz f ρ.1)
  have hd : ∀ ρ, 0 < d ρ := by
    intro ρ
    have h1 : 0 < x := lt_of_lt_of_le (pow_pos (hsκ0 ρ) 4)
      (Finset.single_le_sum (f := fun χ => sz f χ ^ 4) (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ _))
    have := hsκ0 ρ
    exact Real.sqrt_pos.mpr (by positivity)
  have hd2 : ∀ ρ, d ρ ^ 2 = 4 / 27 * x * sz f ρ.1 := by
    intro ρ
    have := hsκ0 ρ
    exact Real.sq_sqrt (by positivity)
  -- the majorant
  have hTE : (TC f + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ)).PosSemidef := by
    refine posSemidef_of_qf ((TC_herm f).add ((posSemidef_self_mul_conjTranspose e).add
      (gram_posSemidef W r hr)).isHermitian) fun F => ?_
    have h1 : qf (e * eᴴ) F = ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 := by
      have h := qf_gram e (fun _ => 1) F
      have h2 : (diagonal (fun _ : κ => ((1 : ℝ) : ℂ))) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      have h3 : qf (e * diagonal (fun _ : κ => ((1 : ℝ) : ℂ)) * eᴴ) F = qf (e * eᴴ) F := by
        rw [h2, Matrix.mul_one]
      rw [← h3]
      refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
      rw [one_mul, heF]
    have h2 := qf_gram W r F
    have h3 : ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 =
        ∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0)
        (fun ρ => ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1))]
      have h4 : ∑ ρ : {ρ : AddChar G ℂ // ¬(ρ ≠ 0 ∧ fh f ρ ≠ 0)},
          ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 * (if ρ.1 = 0 then 0 else 1) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        by_cases h5 : ρ.1 = 0
        · simp [h5]
        · have h6 : fh f ρ.1 = 0 := by
            by_contra h7
            exact ρ.2 ⟨h5, h7⟩
          rw [zc_dot, h6]
          simp
      rw [h4, add_zero]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [if_neg ρ.2.1, mul_one]
    have h8 := T_add_E_nonneg hmean F
    rw [qf_add, qf_add, h1, h3]
    refine h8.trans (le_of_eq ?_)
    congr 2
    exact (Finset.sum_congr rfl fun p _ => by rw [hWF]).trans h2.symm
  have he : eᴴ * e = diagonal (fun ρ => ((a ρ : ℝ) : ℂ)) := by
    ext ρ σ
    change star (zc f ρ.1) ⬝ᵥ zc f σ.1 = _
    by_cases h : ρ = σ
    · subst h
      rw [zc_self h0 hmean, diagonal_apply_eq, ← hsκ]
    · rw [zc_ne h0 (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
  have hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e = diagonal (fun ρ => ((β ρ : ℝ) : ℂ)) := by
    have h1 : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e =
        (Wᴴ * e)ᴴ * (diagonal (fun p => ((r p : ℝ) : ℂ)) * (Wᴴ * e)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ p (ρ : κ), (Wᴴ * e) p ρ = star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1 := fun p ρ => rfl
    rw [h1]
    ext ρ σ
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, diagonal_mul, h2]
    by_cases h : ρ = σ
    · subst h
      rw [diagonal_apply_eq]
      change _ = ((∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [diagonal_apply_ne _ h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h3 : p.1 - p.2 = ρ.1
      · rw [wc_zc_ne h0 (σ := σ.1) (fun h4 => h (Subtype.ext (h3.symm.trans h4)))]
        simp
      · rw [wc_zc_ne h0 h3]
        simp
  have hβ : ∀ ρ, β ρ ≤ d ρ ^ 2 := by
    intro ρ
    rw [hd2, hsκ]
    exact coupling_sum_le h0 ρ.1
  have hB : ∀ F : G × G → ℂ, ∑ p, ‖(Wᴴ *ᵥ F) p‖ ^ 2 ≤ M * nsq F := by
    intro F
    simp only [hWF]
    exact wc_bessel h0 hM F
  have hy : 0 ≤ c4 f := by rw [sum_sz4 h0 hmean, ← hx]; linarith
  have key := small_x_trace_bound (TC_herm f) e W r a d β hTE hr hd he hc hβ hM0 hB hs0 hs1 ht0 ht1
    (k := 4) (by decide) hy (ph f 0 0) (nsq_v0 h0 hmean) (le_of_eq (qf_v0 h0).symm)
  rw [re_trace_TC h0, sum_sz4 h0 hmean, ← hx] at key
  refine le_trans ?_ key
  -- the three sums
  have hsum : ∀ g : AddChar G ℂ → ℝ, (∀ χ, 0 ≤ g χ) → ∑ ρ : κ, g ρ.1 ≤ ∑ χ, g χ := by
    intro g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0) g]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ρ _ => hg _)
  have s1 : ∑ ρ, a ρ ^ (4 + 1) ≤ 3125 / 46656 * x := by
    refine le_trans (Finset.sum_le_sum fun ρ _ => zero_pair_scalar (sz_nonneg f ρ.1) ((hS _).trans hS1)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4) (by norm_num)
  have s2 : ∑ p, r p ^ (4 + 1) * ∑ i, ‖W i p‖ ^ 2 ≤ (1 + S) / 2 * (C * x) :=
    pair_sum_le h0 hmean hS hC
  have s3 : ∑ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * D * (M - 1) := by
    have h1 : ∀ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * D * sz f ρ.1 ^ 2 := by
      intro ρ
      have h2 : d ρ ≤ D := by
        refine le_of_sq_le_sq ?_ hD0
        rw [hd2]
        refine le_trans ?_ hD
        exact mul_le_mul_of_nonneg_left (hS _) (by positivity)
      have h3 : d ρ ^ (4 + 1) = (d ρ ^ 2) ^ 2 * d ρ := by ring
      rw [h3, hd2]
      calc (4 / 27 * x * sz f ρ.1) ^ 2 * d ρ ≤ (4 / 27 * x * sz f ρ.1) ^ 2 * D :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum fun ρ _ => h1 ρ).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (hsum (fun χ => sz f χ ^ 2) fun χ => by positivity).trans (sum_sz2 h0 hmean hM)
  have p1 : 0 ≤ ((1 - s) ^ 4)⁻¹ := by have : 0 < 1 - s := by linarith
                                      positivity
  have p2 : 0 ≤ ((1 - t) ^ 4)⁻¹ := by have : 0 < 1 - t := by linarith
                                      positivity
  have q1 := mul_le_mul_of_nonneg_left s1 p1
  have q2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ M ^ 4)) p2
  have q3 := mul_le_mul_of_nonneg_left s3 (by positivity : (0 : ℝ) ≤ (s ^ 4)⁻¹ + (t ^ 4)⁻¹)
  linarith

/-- **Part S, density at least 1/5.** Same statement as `small_x` in Density5.lean. -/
theorem small_x [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h5 : ∀ g, f g ≤ 5)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.0501) : 1 ≤ t5 f := by
  have h4 := sum_sz4 h0 hmean
  set x := ∑ χ, sz f χ ^ 4 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hx1 : x ≤ 0.0501 := by rw [h4] at hx; linarith
  have hS : ∀ χ, sz f χ ≤ 0.4732 := by
    intro χ
    have h1 : sz f χ ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ χ)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (h1.trans (hx1.trans (by norm_num)))
  have hC : ∀ t : ℝ, 0 ≤ t → t * (x - t ^ 2) ≤ 0.00432 := by
    intro t ht
    have h1 : t * (x - t ^ 2) ≤ t * (0.0501 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
    nlinarith [mul_nonneg ht (sq_nonneg (t - 0.1292)), sq_nonneg (t - 0.1292)]
  have key := small_x_general h0 hmean (M := 5) (by norm_num) h5 (S := 0.4732) (C := 0.00432) (D := 0.0593)
    hS (by norm_num) hC (by norm_num) (by rw [← hxdef]; nlinarith) (s := 2 / 9) (t := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hxdef] at key
  refine le_trans ?_ key
  have h6 : 1 + 5 * x ≤ (1 + x) ^ 5 := by nlinarith [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
  norm_num
  nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 0.0501 - x)]

end final

section second_order

/-! ### Second-order bound for the pair part: `Tr K^5 <= M^3 Tr J^2` -/

lemma rpow_five_half {x : ℝ} (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * √x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add' hx (by norm_num)]
  norm_num

lemma jensen_five_half {ι : Type*} [Fintype ι] (q x : ι → ℝ) (hq : ∀ p, 0 ≤ q p) (hx : ∀ p, 0 ≤ x p)
    {M : ℝ} (hs : ∑ p, q p ≤ M) :
    (∑ p, q p * x p) ^ 5 ≤ M ^ 3 * (∑ p, q p * (x p ^ 2 * √(x p))) ^ 2 := by
  set S := ∑ p, q p with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => hq p
  rcases hS0.eq_or_lt with h0 | h0
  · have h1 : ∀ p, q p = 0 := fun p =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hq p)).mp h0.symm p (Finset.mem_univ p)
    have hM0 : 0 ≤ M := h0 ▸ hs
    simp [h1]
  have h2 := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun p => q p / S) x
    (fun p _ => div_nonneg (hq p) hS0) (by rw [← Finset.sum_div, ← hS, div_self h0.ne'])
    (fun p _ => hx p) (p := 5 / 2) (by norm_num)
  set A := ∑ p, q p * x p with hA
  set B := ∑ p, q p * (x p ^ 2 * √(x p)) with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun p _ => mul_nonneg (hq p) (hx p)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun p _ => mul_nonneg (hq p) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have e1 : ∑ p, q p / S * x p = A / S := by
    rw [hA, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ p, q p / S * x p ^ (5 / 2 : ℝ) = B / S := by
    rw [hB, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rpow_five_half (hx p)]
    ring
  rw [e1, e2, rpow_five_half (div_nonneg hA0 hS0)] at h2
  have h3 := pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) h2 2
  have h4 : ((A / S) ^ 2 * √(A / S)) ^ 2 = (A / S) ^ 5 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA0 hS0)]
    ring
  rw [h4, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h3
  have h5 : A ^ 5 ≤ S ^ 3 * B ^ 2 := by
    have h6 : A ^ 5 * S ^ 2 ≤ (S ^ 3 * B ^ 2) * S ^ 2 := by linarith [h3, (by ring : B ^ 2 * S ^ 5 = (S ^ 3 * B ^ 2) * S ^ 2)]
    exact le_of_mul_le_mul_right h6 (by positivity)
  exact h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hs 3) (by positivity))

variable {𝕜 : Type*} [RCLike 𝕜] {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]

/-- `K = sum r_p |w_p><w_p|`, `W W* <= M`, `sum r_p^(5/2) |w_p><w_p| <= J`: then `Tr K^5 <= M^3 Tr J^2`. -/
theorem trace_gram_pow5_le (W : Matrix n ι 𝕜) (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p) {M : ℝ}
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 ≤ M * nsq v) {J : Matrix n n 𝕜} (hJ : J.PosSemidef)
    (hJW : ∀ v : n → 𝕜, ∑ p, r p ^ 2 * √(r p) * ‖(Wᴴ *ᵥ v) p‖ ^ 2 ≤ qf J v) (hM : 0 ≤ M) :
    RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ (4 + 1)).trace ≤
      M ^ 3 * RCLike.re (J ^ 2).trace := by
  have key := trace_pow_le_of_qf (gram_posSemidef W r hr).isHermitian
    (((M ^ 3 : ℝ) : 𝕜) • J ^ 2) (4 + 1) fun v hv => by
      rw [qf_gram, qf_smul]
      have h1 := jensen_five_half (fun p => ‖(Wᴴ *ᵥ v) p‖ ^ 2) r (fun p => by positivity) hr
        (M := M) (by have := hB v; rwa [hv, mul_one] at this)
      have h2 : ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 * (r p ^ 2 * √(r p)) ≤ qf J v := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => by ring)) (hJW v)
      have h3 : 0 ≤ ∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 * (r p ^ 2 * √(r p)) :=
        Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      calc (∑ p, r p * ‖(Wᴴ *ᵥ v) p‖ ^ 2) ^ (4 + 1) = (∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 * r p) ^ 5 := by
            congr 1
            exact Finset.sum_congr rfl fun p _ => mul_comm _ _
        _ ≤ M ^ 3 * (∑ p, ‖(Wᴴ *ᵥ v) p‖ ^ 2 * (r p ^ 2 * √(r p))) ^ 2 := h1
        _ ≤ M ^ 3 * (qf J v) ^ 2 := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) (by positivity)
        _ ≤ M ^ 3 * qf (J ^ 2) v := mul_le_mul_of_nonneg_left (qf_pow_le hJ v hv 2) (by positivity)
  refine key.trans (le_of_eq ?_)
  rw [trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]

/-- `Tr (sum D_a |φ_a><φ_a|)^2 = sum_{a,b} D_a D_b |<φ_a,φ_b>|^2` -/
lemma re_trace_gram_sq (F : Matrix n ι 𝕜) (D : ι → ℝ) :
    RCLike.re ((F * diagonal (fun p => ((D p : ℝ) : 𝕜)) * Fᴴ) ^ 2).trace =
      ∑ a, ∑ b, D a * D b * ‖(Fᴴ * F) a b‖ ^ 2 := by
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((D p : ℝ) : 𝕜)) with hQ
  set L := Fᴴ * F with hL
  have h1 : ((F * Q * Fᴴ) ^ 2).trace = (Q * L * (Q * L)).trace := by
    rw [sq, Matrix.mul_assoc F Q Fᴴ, Matrix.mul_assoc F, Matrix.trace_mul_comm F, hL]
    simp only [Matrix.mul_assoc]
  have hLH : ∀ a b, L b a = star (L a b) := by
    intro a b
    have : Lᴴ = L := by rw [hL, conjTranspose_mul, conjTranspose_conjTranspose]
    conv_lhs => rw [← this]
    rfl
  rw [h1, trace, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hQ, diagonal_mul, diagonal_mul, hLH a b]
  have h2 : ((D a : ℝ) : 𝕜) * L a b * (((D b : ℝ) : 𝕜) * star (L a b)) =
      ((D a * D b * ‖L a b‖ ^ 2 : ℝ) : 𝕜) := by
    have h3 : L a b * star (L a b) = ((‖L a b‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    calc _ = ((D a : ℝ) : 𝕜) * ((D b : ℝ) : 𝕜) * (L a b * star (L a b)) := by ring
      _ = _ := by rw [h3]; push_cast; ring
  rw [h2, RCLike.ofReal_re]

end second_order

section second_order_chars

/-- the triple sum behind Lemma B, by `2uv <= u^2 + v^2` only -/
lemma triple_sum_le {A : Type*} [AddCommGroup A] [Fintype A] (s : A → ℝ) :
    ∑ α, ∑ β, ∑ γ, 1 / 2 * ((s α * s β * (s γ * s (β + (γ - α)))) ^ 2 * s (α - γ) ^ 4
      + (s α * s β * (s γ * s (β + (γ - α)))) ^ 2 * |s α * s β * (s γ * s (β + (γ - α)))|) ≤
      (∑ χ, s χ ^ 4) ^ 3 := by
  set F : A → ℝ := fun χ => s χ ^ 4 with hF
  set x := ∑ χ, F χ with hx
  have hF0 : ∀ χ, 0 ≤ F χ := fun χ => by positivity
  have h1 : ∀ α β γ, 1 / 2 * ((s α * s β * (s γ * s (β + (γ - α)))) ^ 2 * s (α - γ) ^ 4
      + (s α * s β * (s γ * s (β + (γ - α)))) ^ 2 * |s α * s β * (s γ * s (β + (γ - α)))|) ≤
      1 / 8 * (F α * F β * F (α - γ) + F α * F (α - γ) * F (β + (γ - α)) + F β * F γ * F (α - γ)
        + F γ * F (α - γ) * F (β + (γ - α)) + F α * F γ * F β + F α * F γ * F (β + (γ - α))
        + F α * F β * F (β + (γ - α)) + F β * F γ * F (β + (γ - α))) := by
    intro α β γ
    simp only [hF]
    set a := s α
    set b := s β
    set c := s γ
    set d := s (β + (γ - α))
    have he : 0 ≤ s (α - γ) ^ 4 := by positivity
    set e := s (α - γ) ^ 4
    have p1 : (a * c) ^ 2 ≤ 1 / 2 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
    have q1 : (b * d) ^ 2 ≤ 1 / 2 * (b ^ 4 + d ^ 4) := by nlinarith [sq_nonneg (b ^ 2 - d ^ 2)]
    have g1 : (a * b * (c * d)) ^ 2 ≤ 1 / 4 * ((a ^ 4 + c ^ 4) * (b ^ 4 + d ^ 4)) := by
      calc (a * b * (c * d)) ^ 2 = (a * c) ^ 2 * (b * d) ^ 2 := by ring
        _ ≤ (1 / 2 * (a ^ 4 + c ^ 4)) * (1 / 2 * (b ^ 4 + d ^ 4)) :=
            mul_le_mul p1 q1 (by positivity) (by positivity)
        _ = _ := by ring
    have g2 : (a * b * (c * d)) ^ 2 * |a * b * (c * d)| ≤
        1 / 4 * (a ^ 4 * c ^ 4 * (b ^ 4 + d ^ 4) + (a ^ 4 + c ^ 4) * (b ^ 4 * d ^ 4)) := by
      have e1 : (a * b * (c * d)) ^ 2 * |a * b * (c * d)| = |a * c| ^ 3 * |b * d| ^ 3 := by
        rw [← sq_abs, show a * b * (c * d) = (a * c) * (b * d) by ring, abs_mul]
        ring
      have e2 : |a * c| ^ 3 * |b * d| ^ 3 ≤ 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) := by
        have : 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) - |a * c| ^ 3 * |b * d| ^ 3
            = 1 / 2 * (|a * c| * |b * d|) ^ 2 * (|a * c| - |b * d|) ^ 2 := by
          rw [show (a * c) ^ 4 = |a * c| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
            show (b * d) ^ 4 = |b * d| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
            ← sq_abs (a * c), ← sq_abs (b * d)]
          ring
        have h : 0 ≤ 1 / 2 * (|a * c| * |b * d|) ^ 2 * (|a * c| - |b * d|) ^ 2 := by positivity
        linarith
      have e3 : (a * c) ^ 4 * (b * d) ^ 2 ≤ (a * c) ^ 4 * (1 / 2 * (b ^ 4 + d ^ 4)) :=
        mul_le_mul_of_nonneg_left q1 (by positivity)
      have e4 : (a * c) ^ 2 * (b * d) ^ 4 ≤ (1 / 2 * (a ^ 4 + c ^ 4)) * (b * d) ^ 4 :=
        mul_le_mul_of_nonneg_right p1 (by positivity)
      rw [e1]
      calc |a * c| ^ 3 * |b * d| ^ 3 ≤ 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) := e2
        _ ≤ 1 / 2 * ((a * c) ^ 4 * (1 / 2 * (b ^ 4 + d ^ 4)) + (1 / 2 * (a ^ 4 + c ^ 4)) * (b * d) ^ 4) := by
            linarith
        _ = _ := by ring
    have g3 := mul_le_mul_of_nonneg_right g1 he
    nlinarith [g3, g2]
  have sh1 : ∀ c, ∑ γ, F (c - γ) = x := fun c => Equiv.sum_comp (Equiv.subLeft c) F
  have sh2 : ∀ c, ∑ β, F (β + c) = x := fun c => Equiv.sum_comp (Equiv.addRight c) F
  have sh3 : ∀ c, ∑ α, F (α - c) = x := fun c => Equiv.sum_comp (Equiv.subRight c) F
  have sh4 : ∀ a b, ∑ γ, F (b + (γ - a)) = x := fun a b =>
    Equiv.sum_comp ((Equiv.subRight a).trans (Equiv.addLeft b)) F
  have sh5 : ∀ c b, ∑ α, F (b + (c - α)) = x := fun c b =>
    Equiv.sum_comp ((Equiv.subLeft c).trans (Equiv.addLeft b)) F
  have t1 : ∑ α, ∑ β, ∑ γ, F α * F β * F (α - γ) = x ^ 3 := by
    simp only [← Finset.mul_sum, sh1, ← Finset.sum_mul]; ring
  have t2 : ∑ α, ∑ β, ∑ γ, F α * F (α - γ) * F (β + (γ - α)) = x ^ 3 := by
    have : ∀ α, ∑ β, ∑ γ, F α * F (α - γ) * F (β + (γ - α)) = F α * x * x := by
      intro α
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sh2, sh1, ← Finset.sum_mul]
    simp only [this, ← Finset.sum_mul]; ring
  have t3 : ∑ α, ∑ β, ∑ γ, F β * F γ * F (α - γ) = x ^ 3 := by
    rw [Finset.sum_comm]
    have : ∀ β, ∑ α, ∑ γ, F β * F γ * F (α - γ) = F β * x * x := by
      intro β
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sh3, ← Finset.sum_mul]; rfl
    simp only [this, ← Finset.sum_mul]; ring
  have t4 : ∑ α, ∑ β, ∑ γ, F γ * F (α - γ) * F (β + (γ - α)) = x ^ 3 := by
    have : ∀ α, ∑ β, ∑ γ, F γ * F (α - γ) * F (β + (γ - α)) = ∑ γ, F γ * F (α - γ) * x := by
      intro α
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sh2]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sh3]; ring
  have t5 : ∑ α, ∑ β, ∑ γ, F α * F γ * F β = x ^ 3 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have t6 : ∑ α, ∑ β, ∑ γ, F α * F γ * F (β + (γ - α)) = x ^ 3 := by
    have : ∀ α, ∑ β, ∑ γ, F α * F γ * F (β + (γ - α)) = F α * x * x := by
      intro α
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sh2, ← Finset.sum_mul]; rfl
    simp only [this, ← Finset.sum_mul]; ring
  have t7 : ∑ α, ∑ β, ∑ γ, F α * F β * F (β + (γ - α)) = x ^ 3 := by
    simp only [← Finset.mul_sum, sh4, ← Finset.sum_mul]; ring
  have t8 : ∑ α, ∑ β, ∑ γ, F β * F γ * F (β + (γ - α)) = x ^ 3 := by
    rw [Finset.sum_comm]
    have : ∀ β, ∑ α, ∑ γ, F β * F γ * F (β + (γ - α)) = F β * x * x := by
      intro β
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sh5, ← Finset.sum_mul]; rfl
    simp only [this, ← Finset.sum_mul]; ring
  have pull : ∀ g : A → A → A → ℝ, ∑ α, ∑ β, ∑ γ, 1 / 8 * g α β γ = 1 / 8 * ∑ α, ∑ β, ∑ γ, g α β γ :=
    fun g => by simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun γ _ => h1 α β γ).trans
    (le_of_eq ?_)
  refine (pull _).trans ?_
  simp only [Finset.sum_add_distrib, t1, t2, t3, t4, t5, t6, t7, t8]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- the modulus of a pair, set to `0` at the zero pairs and at the fixed points `β = -α` -/
noncomputable def rz (f : G → ℝ) (a : AddChar G ℂ × AddChar G ℂ) : ℝ :=
  open Classical in if a.2 = -a.1 then 0 else sz f a.1 * sz f a.2

lemma rz_nonneg (f : G → ℝ) (a : AddChar G ℂ × AddChar G ℂ) : 0 ≤ rz f a := by
  unfold rz; split_ifs
  · exact le_rfl
  · exact mul_nonneg (sz_nonneg f _) (sz_nonneg f _)

lemma rz_le (f : G → ℝ) (a : AddChar G ℂ × AddChar G ℂ) : rz f a ≤ sz f a.1 * sz f a.2 := by
  unfold rz; split_ifs
  · exact mul_nonneg (sz_nonneg f _) (sz_nonneg f _)
  · exact le_rfl

lemma sz_neg (f : G → ℝ) (χ : AddChar G ℂ) : sz f (-χ) = sz f χ := by simp [sz, norm_fh_neg]

lemma rz_swap (f : G → ℝ) (a : AddChar G ℂ × AddChar G ℂ) : rz f (-a.2, -a.1) = rz f a := by
  unfold rz
  have h : (-a.1 = - -a.2) ↔ (a.2 = -a.1) := by
    rw [neg_neg]; exact eq_comm
  simp only [h, sz_neg, mul_comm (sz f a.2)]

lemma rz_wc (f : G → ℝ) (a : AddChar G ℂ × AddChar G ℂ) (F : G × G → ℂ) :
    sz f a.1 * sz f a.2 * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 = rz f a * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 := by
  unfold rz; split_ifs with h
  · rw [h, wc_neg]; simp
  · rfl

/-- all characters of `G × G`, as columns -/
noncomputable def PH (f : G → ℝ) : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ :=
  Matrix.of fun p a => ph f a.1 a.2 p

/-- the majorant `J = sum_a r_a^(5/2) |φ_a><φ_a|` of `sum_a r_a^(5/2) |w_a><w_a|` -/
noncomputable def JJ (f : G → ℝ) [DecidableEq (AddChar G ℂ)] : Matrix (G × G) (G × G) ℂ :=
  PH f * diagonal (fun a => ((rz f a ^ 2 * √(rz f a) : ℝ) : ℂ)) * (PH f)ᴴ

lemma JJ_posSemidef (f : G → ℝ) [DecidableEq (AddChar G ℂ)] : (JJ f).PosSemidef :=
  gram_posSemidef (PH f) _ fun a => mul_nonneg (by positivity) (Real.sqrt_nonneg _)

lemma JJ_ge (f : G → ℝ) [DecidableEq (AddChar G ℂ)] (F : G × G → ℂ) :
    ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 2 * √(rz f a) * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 ≤ qf (JJ f) F := by
  set D : AddChar G ℂ × AddChar G ℂ → ℝ := fun a => rz f a ^ 2 * √(rz f a) with hD
  have hD0 : ∀ a, 0 ≤ D a := fun a => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h0 : qf (JJ f) F = ∑ a : AddChar G ℂ × AddChar G ℂ, D a * ‖star (ph f a.1 a.2) ⬝ᵥ F‖ ^ 2 :=
    qf_gram (PH f) D F
  rw [h0]
  let e : AddChar G ℂ × AddChar G ℂ ≃ AddChar G ℂ × AddChar G ℂ :=
    ⟨fun p => (-p.2, -p.1), fun p => (-p.2, -p.1), fun p => by simp, fun p => by simp⟩
  have hDe : ∀ a, D (e a) = D a := fun a => by
    change rz f (-a.2, -a.1) ^ 2 * √(rz f (-a.2, -a.1)) = _
    rw [rz_swap]
  have h1 : ∀ a : AddChar G ℂ × AddChar G ℂ, D a * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 ≤
      1 / 2 * (D a * ‖star (ph f a.1 a.2) ⬝ᵥ F‖ ^ 2)
        + 1 / 2 * (D (e a) * ‖star (ph f (e a).1 (e a).2) ⬝ᵥ F‖ ^ 2) := by
    intro p
    rw [hDe, wc_dot]
    set a := star (ph f p.1 p.2) ⬝ᵥ F
    set b := star (ph f (-p.2) (-p.1)) ⬝ᵥ F
    change _ ≤ 1 / 2 * (D p * ‖a‖ ^ 2) + 1 / 2 * (D p * ‖b‖ ^ 2)
    have h2 : ‖a - eps f p.1 * eps f p.2 * b‖ ≤ ‖a‖ + ‖b‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, eps_norm, eps_norm, one_mul, one_mul]
    have h3 : ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 1 / 4 * ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2 ≤ 1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    calc D p * (1 / 4 * ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2) ≤ D p * (1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (hD0 p)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Equiv.sum_comp e (fun p => D p * ‖star (ph f p.1 p.2) ⬝ᵥ F‖ ^ 2)]
  ring

/-- Lemma B: `Tr J^2 <= sum_a r_a^5 + x^3`. -/
lemma re_trace_JJ_sq {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] :
    RCLike.re ((JJ f) ^ 2).trace ≤
      ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 5 + (∑ χ, sz f χ ^ 4) ^ 3 := by
  set D : AddChar G ℂ × AddChar G ℂ → ℝ := fun a => rz f a ^ 2 * √(rz f a) with hD
  have h1 : RCLike.re ((JJ f) ^ 2).trace = ∑ a, ∑ b, D a * D b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 :=
    re_trace_gram_sq (PH f) D
  have h2 : ∀ a b : AddChar G ℂ × AddChar G ℂ, ((PH f)ᴴ * PH f) a b = star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 :=
    fun a b => rfl
  have h3 : ∀ a b : AddChar G ℂ × AddChar G ℂ, D a * D b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 ≤
      (if b = a then rz f a ^ 5 else 0) + (if b.2 = a.2 + (b.1 - a.1) then
        1 / 2 * ((sz f a.1 * sz f a.2 * (sz f b.1 * sz f (a.2 + (b.1 - a.1)))) ^ 2 * sz f (a.1 - b.1) ^ 4
          + (sz f a.1 * sz f a.2 * (sz f b.1 * sz f (a.2 + (b.1 - a.1)))) ^ 2 *
            |sz f a.1 * sz f a.2 * (sz f b.1 * sz f (a.2 + (b.1 - a.1)))|) else 0) := by
    intro a b
    have hra := rz_nonneg f a
    have hrb := rz_nonneg f b
    rw [h2]
    by_cases hb : b.2 = a.2 + (b.1 - a.1)
    · rw [if_pos hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = fh f (a.1 - b.1) :=
        ph_eq h0 (by rw [hb]; abel)
      rw [hΓ]
      by_cases hab : b = a
      · subst hab
        rw [if_pos rfl, sub_self, fh_zero hmean, norm_one]
        have e1 : D b * D b * 1 ^ 2 = rz f b ^ 5 := by
          simp only [hD]
          calc rz f b ^ 2 * √(rz f b) * (rz f b ^ 2 * √(rz f b)) * 1 ^ 2
              = rz f b ^ 4 * (√(rz f b) * √(rz f b)) := by ring
            _ = _ := by rw [Real.mul_self_sqrt hrb]; ring
        rw [e1]
        have : 0 ≤ (sz f b.1 * sz f b.2 * (sz f b.1 * sz f (b.2 + 0))) ^ 2 * |sz f b.1 * sz f b.2 * (sz f b.1 * sz f (b.2 + 0))| := by positivity
        have : 0 ≤ (sz f b.1 * sz f b.2 * (sz f b.1 * sz f (b.2 + 0))) ^ 2 * sz f 0 ^ 4 := by positivity
        linarith
      · rw [if_neg hab, zero_add]
        have hne : a.1 - b.1 ≠ 0 := by
          intro h
          apply hab
          have h5 : b.1 = a.1 := (sub_eq_zero.mp h).symm
          refine Prod.ext h5 ?_
          rw [hb, h5, sub_self, add_zero]
        have hs : ‖fh f (a.1 - b.1)‖ = sz f (a.1 - b.1) := by simp [sz, hne]
        rw [hs, ← hb]
        set Qv := rz f a * rz f b with hQd
        have hQ0 : 0 ≤ Qv := mul_nonneg hra hrb
        set P := sz f a.1 * sz f a.2 * (sz f b.1 * sz f b.2) with hP
        have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
          (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
        have hQP : Qv ≤ P := mul_le_mul (rz_le f a) (rz_le f b) hrb (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
        have e2 : D a * D b = Qv ^ 2 * √Qv := by
          simp only [hD, hQd]
          rw [Real.sqrt_mul hra]
          ring
        rw [e2, abs_of_nonneg hP0]
        set z := sz f (a.1 - b.1) with hz
        have e3 : Qv ^ 2 * √Qv * z ^ 2 ≤ 1 / 2 * (Qv ^ 2 * z ^ 4 + Qv ^ 2 * Qv) := by
          have h6 := Real.sq_sqrt hQ0
          have h7 : 0 ≤ Qv ^ 2 * (z ^ 2 - √Qv) ^ 2 := by positivity
          nlinarith
        refine e3.trans ?_
        have h8 : Qv ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hQ0 hQP 2
        have h9 : Qv ^ 2 * z ^ 4 ≤ P ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_right h8 (by positivity)
        have h10 : Qv ^ 2 * Qv ≤ P ^ 2 * P := mul_le_mul h8 hQP hQ0 (by positivity)
        linarith
    · rw [if_neg hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = 0 := by
        refine ph_ne h0 fun h => hb ?_
        rw [h]; abel
      rw [hΓ]
      have : 0 ≤ rz f a ^ 5 := pow_nonneg hra 5
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      split_ifs
      · exact this
      · exact le_rfl
  rw [h1]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h3 a b).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ a (fun _ => rz f a ^ 5), if_pos (Finset.mem_univ _)]
  · refine le_trans (le_of_eq ?_) (triple_sum_le (sz f))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp

/-- the diagonal part: `sum_a r_a^5 <= C x` when `t (x - t^2) <= C` for all `t >= 0` -/
lemma rz_sum_le {f : G → ℝ} {C : ℝ} (hC : ∀ t : ℝ, 0 ≤ t → t * ((∑ χ, sz f χ ^ 4) - t ^ 2) ≤ C) :
    ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 5 ≤ C * ∑ χ, sz f χ ^ 4 := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have h1 : ∀ p : AddChar G ℂ × AddChar G ℂ, rz f p ^ 5 =
      (sz f p.1 * sz f p.2) ^ 5 - (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0) := by
    intro p
    unfold rz
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ p : AddChar G ℂ × AddChar G ℂ, (sz f p.1 * sz f p.2) ^ 5 = (∑ χ, sz f χ ^ 5) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h3 : ∑ p : AddChar G ℂ × AddChar G ℂ, (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0) =
      ∑ χ, sz f χ ^ 10 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sz_neg]
    ring
  have h4 : (∑ χ, sz f χ ^ 5) ^ 2 ≤ x * ∑ χ, sz f χ ^ 6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ)) (fun χ => sz f χ ^ 2)
      (fun χ => sz f χ ^ 3)
    have e1 : ∀ χ, sz f χ ^ 2 * sz f χ ^ 3 = sz f χ ^ 5 := fun χ => by ring
    have e2 : ∀ χ, (sz f χ ^ 2) ^ 2 = sz f χ ^ 4 := fun χ => by ring
    have e3 : ∀ χ, (sz f χ ^ 3) ^ 2 = sz f χ ^ 6 := fun χ => by ring
    simpa only [e1, e2, e3] using h
  rw [h2, h3]
  calc (∑ χ, sz f χ ^ 5) ^ 2 - ∑ χ, sz f χ ^ 10 ≤ x * ∑ χ, sz f χ ^ 6 - ∑ χ, sz f χ ^ 10 := by linarith
    _ = ∑ χ, sz f χ ^ 4 * (sz f χ ^ 2 * (x - (sz f χ ^ 2) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun χ _ => by ring
    _ ≤ ∑ χ, sz f χ ^ 4 * C := by
        refine Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left (hC _ (by positivity)) ?_
        exact pow_nonneg (sz_nonneg f χ) 4
    _ = C * x := by rw [← Finset.sum_mul, mul_comm]

/-- **Pair part, second-order bound.** `Tr K^5 <= M^3 (C x + x^3)`. -/
theorem pair_trace_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g, f g ≤ M) {C : ℝ}
    (hC : ∀ t : ℝ, 0 ≤ t → t * ((∑ χ, sz f χ ^ 4) - t ^ 2) ≤ C) :
    RCLike.re (((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) ^ (4 + 1)).trace ≤
      M ^ 3 * (C * (∑ χ, sz f χ ^ 4) + (∑ χ, sz f χ ^ 4) ^ 3) := by
  have h1 := trace_gram_pow5_le (𝕜 := ℂ) (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)
    (rz f) (rz_nonneg f) (M := M) (fun F => wc_bessel h0 hM F) (JJ_posSemidef f) (fun F => JJ_ge f F) hM0
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (re_trace_JJ_sq h0 hmean).trans (add_le_add_left (rz_sum_le hC) _)

end second_order_chars

section lambda_version

variable {𝕜 : Type*} [RCLike 𝕜] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- `block_bound` with a free ratio `lam` between the two halves of the coupling. -/
theorem block_bound_lam (a δ β : κ → ℝ) (ha : ∀ j, 0 ≤ a j) (hδ : ∀ j, 0 < δ j) (b : Matrix κ ι 𝕜)
    (hb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜))) (hβ : ∀ j, β j ≤ δ j ^ 2)
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hl : 0 < lam) {k : ℕ} (hk : Even k) :
    RCLike.re ((fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ C) ^ (k + 1)).trace ≤
      ((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1) + ((1 - t) ^ k)⁻¹ * RCLike.re (C ^ (k + 1)).trace
        + ((s ^ k)⁻¹ * lam ^ (k + 1) + (t ^ k)⁻¹ * (lam⁻¹) ^ (k + 1)) * ∑ j, δ j ^ (k + 1) := by
  have hd : ∀ j, 0 < lam * δ j := fun j => mul_pos hl (hδ j)
  have hD : (bᴴ * diagonal (fun j => (((lam * δ j)⁻¹ : ℝ) : 𝕜)) * b).PosSemidef := by
    have h := gram_posSemidef bᴴ (fun j => (lam * δ j)⁻¹) (fun j => (inv_pos.mpr (hd j)).le)
    rwa [conjTranspose_conjTranspose] at h
  have h1 := block_trace_pow_le a (fun j => lam * δ j) ha hd b hC hk.add_one
  have h2 := trace_add_pow_le hC hD ht0 ht1 k
  have h3 : RCLike.re ((bᴴ * diagonal (fun j => (((lam * δ j)⁻¹ : ℝ) : 𝕜)) * b) ^ (k + 1)).trace
      ≤ (lam⁻¹) ^ (k + 1) * ∑ j, δ j ^ (k + 1) := by
    have h := trace_gram_pow_le bᴴ (fun j => (lam * δ j)⁻¹) (fun j => δ j ^ 2) (fun j => (inv_pos.mpr (hd j)).le)
      (fun j => pow_pos (hδ j) 2)
      (bessel_of_diag bᴴ β (fun j => δ j ^ 2) (by rw [conjTranspose_conjTranspose]; exact hb)
        (fun j => pow_pos (hδ j) 2) hβ) (k := k + 1) (Nat.succ_ne_zero k)
    rw [conjTranspose_conjTranspose] at h
    rw [Finset.mul_sum]
    refine h.trans (Finset.sum_le_sum fun j _ => ?_)
    have h4 : ∑ i, ‖bᴴ i j‖ ^ 2 = β j := by
      have h5 := congrFun (congrFun hb j) j
      rw [Matrix.mul_apply, diagonal_apply_eq] at h5
      have h6 : ((∑ i, ‖bᴴ i j‖ ^ 2 : ℝ) : 𝕜) = ((β j : ℝ) : 𝕜) := by
        rw [← h5, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, norm_star, RCLike.star_def, RCLike.mul_conj]
        push_cast
        ring
      exact_mod_cast h6
    rw [h4]
    have hdj := hδ j
    have e : (lam * δ j)⁻¹ * δ j ^ 2 = lam⁻¹ * δ j := by field_simp
    rw [e]
    calc (lam⁻¹ * δ j) ^ (k + 1) / δ j ^ 2 * β j ≤ (lam⁻¹ * δ j) ^ (k + 1) / δ j ^ 2 * δ j ^ 2 := by
          gcongr
          exact hβ j
      _ = (lam⁻¹ * δ j) ^ (k + 1) := by field_simp
      _ = _ := mul_pow _ _ _
  have h5 : ∑ j, (a j + lam * δ j) ^ (k + 1) ≤
      ((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1) + (s ^ k)⁻¹ * (lam ^ (k + 1) * ∑ j, δ j ^ (k + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := add_pow_le_weighted (ha j) (hd j).le hs0 hs1 k
    rwa [mul_pow] at this
  have h6 : (t ^ k)⁻¹ * RCLike.re ((bᴴ * diagonal (fun j => (((lam * δ j)⁻¹ : ℝ) : 𝕜)) * b) ^ (k + 1)).trace
      ≤ (t ^ k)⁻¹ * ((lam⁻¹) ^ (k + 1) * ∑ j, δ j ^ (k + 1)) := by gcongr
  rw [add_mul, mul_assoc, mul_assoc]
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `small_x_trace_bound` with the ratio `lam` and any bound `K` for the pair part. -/
theorem small_x_trace_bound_lam {T : Matrix n n 𝕜} (hT : T.IsHermitian)
    (e : Matrix n κ 𝕜) (W : Matrix n ι 𝕜) (r : ι → ℝ) (a δ β : κ → ℝ)
    (hTE : (T + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ)).PosSemidef)
    (hr : ∀ p, 0 ≤ r p) (hδ : ∀ j, 0 < δ j)
    (he : eᴴ * e = diagonal (fun j => ((a j : ℝ) : 𝕜)))
    (hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) * e = diagonal (fun j => ((β j : ℝ) : 𝕜)))
    (hβ : ∀ j, β j ≤ δ j ^ 2) {k : ℕ} (hk : Even k) {K : ℝ}
    (hK : RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ (k + 1)).trace ≤ K)
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hl : 0 < lam)
    {y : ℝ} (hy : 0 ≤ y) (v : n → 𝕜) (hv : nsq v = 1) (hyv : y ≤ qf T v) :
    y ^ (k + 1) - (((1 - s) ^ k)⁻¹ * ∑ j, a j ^ (k + 1) + ((1 - t) ^ k)⁻¹ * K
        + ((s ^ k)⁻¹ * lam ^ (k + 1) + (t ^ k)⁻¹ * (lam⁻¹) ^ (k + 1)) * ∑ j, δ j ^ (k + 1)) ≤
      RCLike.re (T ^ (k + 1)).trace := by
  have hE : (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ).PosSemidef :=
    (posSemidef_self_mul_conjTranspose e).add (gram_posSemidef W r hr)
  have h1 := le_trace_pow hT hE hTE hk.add_one hy v hv hyv
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, diagonal_conjTranspose]
    congr 1
    ext p
    simp
  have hQQ : Q * Q = diagonal (fun p => ((r p : ℝ) : 𝕜)) := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    ext p
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr p)]
  set V : Matrix n ι 𝕜 := W * Q with hV
  have hVV : V * Vᴴ = W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ := by
    rw [hV, conjTranspose_mul, hQH, ← hQQ]
    simp only [Matrix.mul_assoc]
  set b : Matrix κ ι 𝕜 := eᴴ * V with hb
  have hbH : bᴴ = Vᴴ * e := by rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hbb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜)) := by
    rw [← hc, ← hVV, hbH, hb]
    simp only [Matrix.mul_assoc]
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    have h1 : (eᴴ * e).PosSemidef := posSemidef_conjTranspose_mul_self e
    have h2 := h1.diag_nonneg (i := j)
    rw [he, diagonal_apply_eq] at h2
    exact (RCLike.ofReal_nonneg (K := 𝕜)).mp h2
  have h2 : e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ = fromCols e V * (fromCols e V)ᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hVV]
  have h3 : (fromCols e V)ᴴ * fromCols e V =
      fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ (Vᴴ * V) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, he, hbH]
  have h4 : RCLike.re ((Vᴴ * V) ^ (k + 1)).trace ≤ K := by
    rw [trace_mul_pow_comm _ _ (Nat.succ_ne_zero k), hVV]
    exact hK
  rw [h2, trace_mul_pow_comm _ _ (show k + 1 ≠ 0 from Nat.succ_ne_zero k), h3] at h1
  have h5 := block_bound_lam a δ β ha hδ b hbb hβ (posSemidef_conjTranspose_mul_self V) hs0 hs1 ht0 ht1 hl hk
  have h6 : 0 ≤ ((1 - t) ^ k)⁻¹ := by
    have : 0 < 1 - t := by linarith
    positivity
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  linarith

end lambda_version

section density_sixth

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Part S before the numbers, second-order version.** `x = c4 f - 1`, `|f^| <= 1`, `t (x - t^2) <= C`,
`(4/27) x u <= 16 q^2`. -/
theorem small_x_general_two [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g, f g ≤ M) {C q u : ℝ} (hS : ∀ χ, sz f χ ≤ 1)
    (hC : ∀ t : ℝ, 0 ≤ t → t * ((∑ χ, sz f χ ^ 4) - t ^ 2) ≤ C) (hq : 0 ≤ q) (hu : 0 < u)
    (hD : 4 / 27 * (∑ χ, sz f χ ^ 4) * u ≤ 16 * q ^ 2)
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hl : 0 < lam) :
    (1 + ∑ χ, sz f χ ^ 4) ^ 5
      - (((1 - s) ^ 4)⁻¹ * (3125 / 46656 * ∑ χ, sz f χ ^ 4)
        + ((1 - t) ^ 4)⁻¹ * (M ^ 3 * (C * (∑ χ, sz f χ ^ 4) + (∑ χ, sz f χ ^ 4) ^ 3))
        + ((s ^ 4)⁻¹ * lam ^ 5 + (t ^ 4)⁻¹ * (lam⁻¹) ^ 5) * ((4 / 27 * ∑ χ, sz f χ ^ 4) ^ 2 *
          (3 * q * (M - 1) + q / u ^ 2 * ∑ χ, sz f χ ^ 4))) ≤ t5 f := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  let κ := {ρ : AddChar G ℂ // ρ ≠ 0 ∧ fh f ρ ≠ 0}
  have hsκ : ∀ ρ : κ, sz f ρ.1 = ‖fh f ρ.1‖ := fun ρ => by simp [sz, ρ.2.1]
  have hsκ0 : ∀ ρ : κ, 0 < sz f ρ.1 := fun ρ => by rw [hsκ]; exact norm_pos_iff.mpr ρ.2.2
  let e : Matrix (G × G) κ ℂ := Matrix.of fun p ρ => zc f ρ.1 p
  let W : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ := Matrix.of fun p a => wc f a.1 a.2 p
  let r : AddChar G ℂ × AddChar G ℂ → ℝ := rz f
  have hr : ∀ p, 0 ≤ r p := rz_nonneg f
  have heF : ∀ (F : G × G → ℂ) (ρ : κ), (eᴴ *ᵥ F) ρ = star (zc f ρ.1) ⬝ᵥ F := fun F ρ => rfl
  have hWF : ∀ (F : G × G → ℂ) (p), (Wᴴ *ᵥ F) p = star (wc f p.1 p.2) ⬝ᵥ F := fun F p => rfl
  let a : κ → ℝ := fun ρ => sz f ρ.1 * (1 - sz f ρ.1)
  let β : κ → ℝ := fun ρ => ∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2
  let d : κ → ℝ := fun ρ => √(4 / 27 * x * sz f ρ.1)
  have hd : ∀ ρ, 0 < d ρ := by
    intro ρ
    have h1 : 0 < x := lt_of_lt_of_le (pow_pos (hsκ0 ρ) 4)
      (Finset.single_le_sum (f := fun χ => sz f χ ^ 4) (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ _))
    have := hsκ0 ρ
    exact Real.sqrt_pos.mpr (by positivity)
  have hd2 : ∀ ρ, d ρ ^ 2 = 4 / 27 * x * sz f ρ.1 := by
    intro ρ
    have := hsκ0 ρ
    exact Real.sq_sqrt (by positivity)
  -- the majorant
  have hTE : (TC f + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ)).PosSemidef := by
    refine posSemidef_of_qf ((TC_herm f).add ((posSemidef_self_mul_conjTranspose e).add
      (gram_posSemidef W r hr)).isHermitian) fun F => ?_
    have h1 : qf (e * eᴴ) F = ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 := by
      have h := qf_gram e (fun _ => 1) F
      have h2 : (diagonal (fun _ : κ => ((1 : ℝ) : ℂ))) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      have h3 : qf (e * diagonal (fun _ : κ => ((1 : ℝ) : ℂ)) * eᴴ) F = qf (e * eᴴ) F := by
        rw [h2, Matrix.mul_one]
      rw [← h3]
      refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
      rw [one_mul, heF]
    have h2 := qf_gram W r F
    have h3 : ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 =
        ∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0)
        (fun ρ => ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1))]
      have h4 : ∑ ρ : {ρ : AddChar G ℂ // ¬(ρ ≠ 0 ∧ fh f ρ ≠ 0)},
          ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 * (if ρ.1 = 0 then 0 else 1) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        by_cases h5 : ρ.1 = 0
        · simp [h5]
        · have h6 : fh f ρ.1 = 0 := by
            by_contra h7
            exact ρ.2 ⟨h5, h7⟩
          rw [zc_dot, h6]
          simp
      rw [h4, add_zero]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [if_neg ρ.2.1, mul_one]
    have h8 := T_add_E_nonneg hmean F
    rw [qf_add, qf_add, h1, h3]
    refine h8.trans (le_of_eq ?_)
    congr 2
    exact (Finset.sum_congr rfl fun p _ => by rw [hWF]; exact rz_wc f p F).trans h2.symm
  have he : eᴴ * e = diagonal (fun ρ => ((a ρ : ℝ) : ℂ)) := by
    ext ρ σ
    change star (zc f ρ.1) ⬝ᵥ zc f σ.1 = _
    by_cases h : ρ = σ
    · subst h
      rw [zc_self h0 hmean, diagonal_apply_eq, ← hsκ]
    · rw [zc_ne h0 (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
  have hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e = diagonal (fun ρ => ((β ρ : ℝ) : ℂ)) := by
    have h1 : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e =
        (Wᴴ * e)ᴴ * (diagonal (fun p => ((r p : ℝ) : ℂ)) * (Wᴴ * e)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ p (ρ : κ), (Wᴴ * e) p ρ = star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1 := fun p ρ => rfl
    rw [h1]
    ext ρ σ
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, diagonal_mul, h2]
    by_cases h : ρ = σ
    · subst h
      rw [diagonal_apply_eq]
      change _ = ((∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [diagonal_apply_ne _ h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h3 : p.1 - p.2 = ρ.1
      · rw [wc_zc_ne h0 (σ := σ.1) (fun h4 => h (Subtype.ext (h3.symm.trans h4)))]
        simp
      · rw [wc_zc_ne h0 h3]
        simp
  have hβ : ∀ ρ, β ρ ≤ d ρ ^ 2 := by
    intro ρ
    rw [hd2, hsκ]
    refine le_trans (le_of_eq ?_) (coupling_sum_le h0 ρ.1)
    exact Finset.sum_congr rfl fun p _ => (rz_wc f p _).symm
  have hy : 0 ≤ c4 f := by rw [sum_sz4 h0 hmean, ← hx]; linarith
  have hK : RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) ^ (4 + 1)).trace ≤
      M ^ 3 * (C * x + x ^ 3) := pair_trace_le h0 hmean hM0 hM hC
  have key := small_x_trace_bound_lam (TC_herm f) e W r a d β hTE hr hd he hc hβ
    (k := 4) (by decide) hK hs0 hs1 ht0 ht1 hl hy (ph f 0 0) (nsq_v0 h0 hmean) (le_of_eq (qf_v0 h0).symm)
  rw [re_trace_TC h0, sum_sz4 h0 hmean, ← hx] at key
  refine le_trans ?_ key
  -- the sums over the zero pairs
  have hsum : ∀ g : AddChar G ℂ → ℝ, (∀ χ, 0 ≤ g χ) → ∑ ρ : κ, g ρ.1 ≤ ∑ χ, g χ := by
    intro g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0) g]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ρ _ => hg _)
  have s1 : ∑ ρ, a ρ ^ (4 + 1) ≤ 3125 / 46656 * x := by
    refine le_trans (Finset.sum_le_sum fun ρ _ => zero_pair_scalar (sz_nonneg f ρ.1) (hS _)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4) (by norm_num)
  have s3 : ∑ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * (M - 1) + q / u ^ 2 * x) := by
    have h1 : ∀ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * sz f ρ.1 ^ 2 + q / u ^ 2 * sz f ρ.1 ^ 4) := by
      intro ρ
      have hs := hsκ0 ρ
      set σ := sz f ρ.1 with hσ
      have h2 : d ρ ≤ 3 * q + q * (σ / u) ^ 2 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hd2, ← hσ]
        have h3 : 4 / 27 * x * σ = 4 / 27 * x * u * (σ / u) := by field_simp
        have h4 : 0 ≤ σ / u := by positivity
        have h5 : 16 * q ^ 2 * (σ / u) ≤ (3 * q + q * (σ / u) ^ 2) ^ 2 := by
          have : (3 * q + q * (σ / u) ^ 2) ^ 2 - 16 * q ^ 2 * (σ / u) =
              q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by ring
          have h6 : 0 ≤ q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by positivity
          linarith
        rw [h3]
        exact (mul_le_mul_of_nonneg_right hD h4).trans h5
      have h3 : d ρ ^ (4 + 1) = (d ρ ^ 2) ^ 2 * d ρ := by ring
      rw [h3, hd2, ← hσ]
      calc (4 / 27 * x * σ) ^ 2 * d ρ ≤ (4 / 27 * x * σ) ^ 2 * (3 * q + q * (σ / u) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp
    refine (Finset.sum_le_sum fun ρ _ => h1 ρ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 := (hsum (fun χ => sz f χ ^ 2) fun χ => by positivity).trans (sum_sz2 h0 hmean hM)
    have h8 := hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4
    exact add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity)) (mul_le_mul_of_nonneg_left h8 (by positivity))
  have p1 : 0 ≤ ((1 - s) ^ 4)⁻¹ := by have : 0 < 1 - s := by linarith
                                      positivity
  have q1 := mul_le_mul_of_nonneg_left s1 p1
  have q3 := mul_le_mul_of_nonneg_left s3
    (by positivity : (0 : ℝ) ≤ (s ^ 4)⁻¹ * lam ^ 5 + (t ^ 4)⁻¹ * (lam⁻¹) ^ 5)
  linarith

/-- **Part S, density at least 1/6.** -/
theorem small_x_six [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 6)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.0727) : 1 ≤ t5 f := by
  have h4 := sum_sz4 h0 hmean
  set x := ∑ χ, sz f χ ^ 4 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hx1 : x ≤ 0.0727 := by rw [h4] at hx; linarith
  have hS : ∀ χ, sz f χ ≤ 1 := by
    intro χ
    have h1 : sz f χ ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ χ)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (h1.trans (hx1.trans (by norm_num)))
  have hC : ∀ t : ℝ, 0 ≤ t → t * (x - t ^ 2) ≤ 0.007546 := by
    intro t ht
    have h1 : t * (x - t ^ 2) ≤ t * (0.0727 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
    nlinarith [mul_nonneg ht (sq_nonneg (t - 0.15567)), sq_nonneg (t - 0.15567)]
  have key := small_x_general_two h0 hmean (M := 6) (by norm_num) h6 (C := 0.007546) (q := 0.00902) (u := 0.1206)
    hS hC (by norm_num) (by norm_num) (by rw [← hxdef]; nlinarith) (s := 2 / 5) (t := 3 / 40) (lam := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hxdef] at key
  refine le_trans ?_ key
  have h7 : 1 + 5 * x ≤ (1 + x) ^ 5 := by nlinarith [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
  have h8 : x ^ 2 ≤ 0.0727 * x := by nlinarith
  have h9 : x ^ 3 ≤ 0.0727 ^ 2 * x := by nlinarith [mul_nonneg hx0 hx0]
  norm_num at h9 h8 ⊢
  nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 0.0727 - x)]

end density_sixth

section joint

lemma pointwise_le (a b c d e : ℝ) (he : 0 ≤ e) :
    1 / 2 * ((a * b * (c * d)) ^ 2 * e + (a * b * (c * d)) ^ 2 * |a * b * (c * d)|) ≤
      1 / 8 * (e * (a ^ 4 * b ^ 4) + e * (a ^ 4 * d ^ 4) + e * (b ^ 4 * c ^ 4) + e * (c ^ 4 * d ^ 4)
        + a ^ 4 * (c ^ 4 * b ^ 4) + c ^ 4 * (a ^ 4 * d ^ 4) + b ^ 4 * (a ^ 4 * d ^ 4) + d ^ 4 * (b ^ 4 * c ^ 4)) := by
  have p1 : (a * c) ^ 2 ≤ 1 / 2 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
  have q1 : (b * d) ^ 2 ≤ 1 / 2 * (b ^ 4 + d ^ 4) := by nlinarith [sq_nonneg (b ^ 2 - d ^ 2)]
  have g1 : (a * b * (c * d)) ^ 2 ≤ 1 / 4 * ((a ^ 4 + c ^ 4) * (b ^ 4 + d ^ 4)) := by
    calc (a * b * (c * d)) ^ 2 = (a * c) ^ 2 * (b * d) ^ 2 := by ring
      _ ≤ (1 / 2 * (a ^ 4 + c ^ 4)) * (1 / 2 * (b ^ 4 + d ^ 4)) :=
          mul_le_mul p1 q1 (by positivity) (by positivity)
      _ = _ := by ring
  have g2 : (a * b * (c * d)) ^ 2 * |a * b * (c * d)| ≤
      1 / 4 * (a ^ 4 * c ^ 4 * (b ^ 4 + d ^ 4) + (a ^ 4 + c ^ 4) * (b ^ 4 * d ^ 4)) := by
    have e1 : (a * b * (c * d)) ^ 2 * |a * b * (c * d)| = |a * c| ^ 3 * |b * d| ^ 3 := by
      rw [← sq_abs, show a * b * (c * d) = (a * c) * (b * d) by ring, abs_mul]
      ring
    have e2 : |a * c| ^ 3 * |b * d| ^ 3 ≤ 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) := by
      have : 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) - |a * c| ^ 3 * |b * d| ^ 3
          = 1 / 2 * (|a * c| * |b * d|) ^ 2 * (|a * c| - |b * d|) ^ 2 := by
        rw [show (a * c) ^ 4 = |a * c| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
          show (b * d) ^ 4 = |b * d| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)],
          ← sq_abs (a * c), ← sq_abs (b * d)]
        ring
      have h : 0 ≤ 1 / 2 * (|a * c| * |b * d|) ^ 2 * (|a * c| - |b * d|) ^ 2 := by positivity
      linarith
    have e3 : (a * c) ^ 4 * (b * d) ^ 2 ≤ (a * c) ^ 4 * (1 / 2 * (b ^ 4 + d ^ 4)) :=
      mul_le_mul_of_nonneg_left q1 (by positivity)
    have e4 : (a * c) ^ 2 * (b * d) ^ 4 ≤ (1 / 2 * (a ^ 4 + c ^ 4)) * (b * d) ^ 4 :=
      mul_le_mul_of_nonneg_right p1 (by positivity)
    rw [e1]
    calc |a * c| ^ 3 * |b * d| ^ 3 ≤ 1 / 2 * ((a * c) ^ 4 * (b * d) ^ 2 + (a * c) ^ 2 * (b * d) ^ 4) := e2
      _ ≤ 1 / 2 * ((a * c) ^ 4 * (1 / 2 * (b ^ 4 + d ^ 4)) + (1 / 2 * (a ^ 4 + c ^ 4)) * (b * d) ^ 4) := by
          linarith
      _ = _ := by ring
  have g3 := mul_le_mul_of_nonneg_right g1 he
  nlinarith [g3, g2]

/-- the triple sum behind Lemma B with the excluded coincidences: `sum_c F_c (x - F_c)^2` instead of `x^3` -/
lemma triple_sum_joint {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (s : A → ℝ)
    (hs : ∀ χ, s (-χ) = s χ) (hs0 : s 0 = 0) :
    ∑ t : A × A × A, (if t.2.2 = t.1 ∨ t.2.1 = -t.1 ∨ t.2.1 + (t.2.2 - t.1) = -t.2.2 then 0 else
      1 / 2 * ((s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))) ^ 2 * s (t.1 - t.2.2) ^ 4
      + (s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))) ^ 2 *
        |s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))|)) ≤
      ∑ c, s c ^ 4 * ((∑ χ, s χ ^ 4) - s c ^ 4) ^ 2 := by
  set F : A → ℝ := fun χ => s χ ^ 4 with hF
  set x := ∑ χ, s χ ^ 4 with hx
  have hF0 : ∀ χ, 0 ≤ F χ := fun χ => by positivity
  have hFn : ∀ χ, F (-χ) = F χ := fun χ => by simp only [hF, hs]
  let g : A × A × A → ℝ := fun t => F t.1 * ((if t.2.1 = t.1 then 0 else F t.2.1) * (if t.2.2 = t.1 then 0 else F t.2.2))
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    refine mul_nonneg (hF0 _) (mul_nonneg ?_ ?_) <;> split_ifs <;> first | exact le_rfl | exact hF0 _
  have hin : ∀ c, ∑ p, (if p = c then 0 else F p) = x - F c := by
    intro c
    have h1 : ∀ p, (if p = c then 0 else F p) = F p - (if p = c then F p else 0) := by
      intro p; split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ c F, if_pos (Finset.mem_univ _)]
  have hg : ∑ t, g t = ∑ c, F c * (x - F c) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ∑ y : A × A, F c * ((if y.1 = c then 0 else F y.1) * (if y.2 = c then 0 else F y.2)) = _
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    have := Finset.sum_mul_sum (Finset.univ : Finset A) (Finset.univ : Finset A)
      (fun p => if p = c then 0 else F p) (fun q => if q = c then 0 else F q)
    rw [hin] at this
    rw [sq, this]
  have ab : ∀ a b c d : A, a = b → d = b - a → d = 0 := by
    intro a b c d h1 h2; rw [h2, h1, sub_self]
  let e1 : A × A × A ≃ A × A × A := ⟨fun t => (t.1 - t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.2.1 - t.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e2 : A × A × A ≃ A × A × A := ⟨fun t => (t.1 - t.2.2, t.1, -(t.2.1 + (t.2.2 - t.1))),
    fun t => (t.2.1, -t.2.2 + t.1, t.2.1 - t.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e3 : A × A × A ≃ A × A × A := ⟨fun t => (t.1 - t.2.2, t.2.1, -t.2.2),
    fun t => (t.1 - t.2.2, t.2.1, -t.2.2),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e4 : A × A × A ≃ A × A × A := ⟨fun t => (t.1 - t.2.2, -t.2.2, -(t.2.1 + (t.2.2 - t.1))),
    fun t => (t.1 - t.2.1, -t.2.2 + t.1, -t.2.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e5 : A × A × A ≃ A × A × A := ⟨fun t => (t.1, t.2.2, -t.2.1), fun t => (t.1, -t.2.2, t.2.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e6 : A × A × A ≃ A × A × A := ⟨fun t => (t.2.2, t.1, -(t.2.1 + (t.2.2 - t.1))),
    fun t => (t.2.1, -t.2.2 - (t.1 - t.2.1), t.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e7 : A × A × A ≃ A × A × A := ⟨fun t => (t.2.1, -t.1, t.2.1 + (t.2.2 - t.1)),
    fun t => (-t.2.1, t.1, t.2.2 - t.1 - t.2.1),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  let e8 : A × A × A ≃ A × A × A := ⟨fun t => (t.2.1 + (t.2.2 - t.1), t.2.1, -t.2.2),
    fun t => (t.2.1 - t.2.2 - t.1, t.2.1, -t.2.2),
    fun t => by ext <;> dsimp <;> abel, fun t => by ext <;> dsimp <;> abel⟩
  have key : ∀ t : A × A × A, (if t.2.2 = t.1 ∨ t.2.1 = -t.1 ∨ t.2.1 + (t.2.2 - t.1) = -t.2.2 then 0 else
      1 / 2 * ((s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))) ^ 2 * s (t.1 - t.2.2) ^ 4
      + (s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))) ^ 2 *
        |s t.1 * s t.2.1 * (s t.2.2 * s (t.2.1 + (t.2.2 - t.1)))|)) ≤
      1 / 8 * (g (e1 t) + g (e2 t) + g (e3 t) + g (e4 t) + g (e5 t) + g (e6 t) + g (e7 t) + g (e8 t)) := by
    rintro ⟨α, β, γ⟩
    have hR : 0 ≤ 1 / 8 * (g (e1 (α, β, γ)) + g (e2 (α, β, γ)) + g (e3 (α, β, γ)) + g (e4 (α, β, γ))
        + g (e5 (α, β, γ)) + g (e6 (α, β, γ)) + g (e7 (α, β, γ)) + g (e8 (α, β, γ))) := by
      have := hg0 (e1 (α, β, γ)); have := hg0 (e2 (α, β, γ)); have := hg0 (e3 (α, β, γ))
      have := hg0 (e4 (α, β, γ)); have := hg0 (e5 (α, β, γ)); have := hg0 (e6 (α, β, γ))
      have := hg0 (e7 (α, β, γ)); have := hg0 (e8 (α, β, γ))
      positivity
    dsimp only
    by_cases hc : γ = α ∨ β = -α ∨ β + (γ - α) = -γ
    · rw [if_pos hc]; exact hR
    rw [if_neg hc]
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    by_cases hz : s α * s β * (s γ * s (β + (γ - α))) = 0
    · rw [hz]; simpa using hR
    have za : α ≠ 0 := fun h => hz (by rw [h, hs0]; ring)
    have zb : β ≠ 0 := fun h => hz (by rw [show s β = 0 by rw [h, hs0]]; ring)
    have zc : γ ≠ 0 := fun h => hz (by rw [show s γ = 0 by rw [h, hs0]]; ring)
    have zd : β + (γ - α) ≠ 0 := fun h => hz (by rw [h, hs0]; ring)
    have n1 : α ≠ α - γ := fun h => zc (by rw [show γ = α - (α - γ) by abel, ← h, sub_self])
    have n2 : β ≠ α - γ := fun h => zd (by rw [show β + (γ - α) = β - (α - γ) by abel, ← h, sub_self])
    have n3 : -(β + (γ - α)) ≠ α - γ := fun h => zb (by
      rw [show β = (α - γ) - -(β + (γ - α)) by abel, h, sub_self])
    have n4 : -γ ≠ α - γ := fun h => za (by rw [show α = (α - γ) - -γ by abel, ← h, sub_self])
    have n5 : -β ≠ α := fun h => c2 (by rw [← h, neg_neg])
    have n6 : -(β + (γ - α)) ≠ γ := fun h => c3 (by
      have h' := congrArg Neg.neg h
      rwa [neg_neg] at h')
    have n7 : β + (γ - α) ≠ β := fun h => c1 (by
      have h' : γ - α = 0 := by simpa using h
      exact sub_eq_zero.mp h')
    have g1 : g (e1 (α, β, γ)) = F (α - γ) * (F α * F β) := by
      change F (α - γ) * ((if α = α - γ then 0 else F α) * (if β = α - γ then 0 else F β)) = _
      rw [if_neg n1, if_neg n2]
    have g2 : g (e2 (α, β, γ)) = F (α - γ) * (F α * F (β + (γ - α))) := by
      change F (α - γ) * ((if α = α - γ then 0 else F α) *
        (if -(β + (γ - α)) = α - γ then 0 else F (-(β + (γ - α))))) = _
      rw [if_neg n1, if_neg n3, hFn]
    have g3 : g (e3 (α, β, γ)) = F (α - γ) * (F β * F γ) := by
      change F (α - γ) * ((if β = α - γ then 0 else F β) * (if -γ = α - γ then 0 else F (-γ))) = _
      rw [if_neg n2, if_neg n4, hFn]
    have g4 : g (e4 (α, β, γ)) = F (α - γ) * (F γ * F (β + (γ - α))) := by
      change F (α - γ) * ((if -γ = α - γ then 0 else F (-γ)) *
        (if -(β + (γ - α)) = α - γ then 0 else F (-(β + (γ - α))))) = _
      rw [if_neg n4, if_neg n3, hFn, hFn]
    have g5 : g (e5 (α, β, γ)) = F α * (F γ * F β) := by
      change F α * ((if γ = α then 0 else F γ) * (if -β = α then 0 else F (-β))) = _
      rw [if_neg c1, if_neg n5, hFn]
    have g6 : g (e6 (α, β, γ)) = F γ * (F α * F (β + (γ - α))) := by
      change F γ * ((if α = γ then 0 else F α) * (if -(β + (γ - α)) = γ then 0 else F (-(β + (γ - α))))) = _
      rw [if_neg (Ne.symm c1), if_neg n6, hFn]
    have g7 : g (e7 (α, β, γ)) = F β * (F α * F (β + (γ - α))) := by
      change F β * ((if -α = β then 0 else F (-α)) * (if β + (γ - α) = β then 0 else F (β + (γ - α)))) = _
      rw [if_neg (Ne.symm c2), if_neg n7, hFn]
    have g8 : g (e8 (α, β, γ)) = F (β + (γ - α)) * (F β * F γ) := by
      change F (β + (γ - α)) * ((if β = β + (γ - α) then 0 else F β) *
        (if -γ = β + (γ - α) then 0 else F (-γ))) = _
      rw [if_neg (Ne.symm n7), if_neg (Ne.symm c3), hFn]
    rw [g1, g2, g3, g4, g5, g6, g7, g8]
    exact pointwise_le (s α) (s β) (s γ) (s (β + (γ - α))) (s (α - γ) ^ 4) (by positivity)
  refine (Finset.sum_le_sum fun t _ => key t).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [Equiv.sum_comp e1 g, Equiv.sum_comp e2 g, Equiv.sum_comp e3 g, Equiv.sum_comp e4 g, Equiv.sum_comp e5 g,
    Equiv.sum_comp e6 g, Equiv.sum_comp e7 g, Equiv.sum_comp e8 g, hg]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Lemma B, joint form: `Tr J^2 <= sum_a r_a^5 + sum_c F_c (x - F_c)^2`, `F = |f^|^4`. -/
lemma re_trace_JJ_sq_joint {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] :
    RCLike.re ((JJ f) ^ 2).trace ≤
      ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 5 +
        ∑ c, sz f c ^ 4 * ((∑ χ, sz f χ ^ 4) - sz f c ^ 4) ^ 2 := by
  set D : AddChar G ℂ × AddChar G ℂ → ℝ := fun a => rz f a ^ 2 * √(rz f a) with hD
  have h1 : RCLike.re ((JJ f) ^ 2).trace = ∑ a, ∑ b, D a * D b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 :=
    re_trace_gram_sq (PH f) D
  have h2 : ∀ a b : AddChar G ℂ × AddChar G ℂ, ((PH f)ᴴ * PH f) a b = star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 :=
    fun a b => rfl
  let H : AddChar G ℂ → AddChar G ℂ → AddChar G ℂ → ℝ := fun α β γ =>
    if γ = α ∨ β = -α ∨ β + (γ - α) = -γ then 0 else
      1 / 2 * ((sz f α * sz f β * (sz f γ * sz f (β + (γ - α)))) ^ 2 * sz f (α - γ) ^ 4
      + (sz f α * sz f β * (sz f γ * sz f (β + (γ - α)))) ^ 2 *
        |sz f α * sz f β * (sz f γ * sz f (β + (γ - α)))|)
  have hH0 : ∀ α β γ, 0 ≤ H α β γ := by
    intro α β γ
    dsimp only [H]
    split_ifs
    · exact le_rfl
    · positivity
  have h3 : ∀ a b : AddChar G ℂ × AddChar G ℂ, D a * D b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 ≤
      (if b = a then rz f a ^ 5 else 0) + (if b.2 = a.2 + (b.1 - a.1) then H a.1 a.2 b.1 else 0) := by
    intro a b
    have hra := rz_nonneg f a
    have hrb := rz_nonneg f b
    rw [h2]
    by_cases hb : b.2 = a.2 + (b.1 - a.1)
    · rw [if_pos hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = fh f (a.1 - b.1) :=
        ph_eq h0 (by rw [hb]; abel)
      rw [hΓ]
      by_cases hab : b = a
      · subst hab
        rw [if_pos rfl, sub_self, fh_zero hmean, norm_one]
        have e1 : D b * D b * 1 ^ 2 = rz f b ^ 5 := by
          simp only [hD]
          calc rz f b ^ 2 * √(rz f b) * (rz f b ^ 2 * √(rz f b)) * 1 ^ 2
              = rz f b ^ 4 * (√(rz f b) * √(rz f b)) := by ring
            _ = _ := by rw [Real.mul_self_sqrt hrb]; ring
        rw [e1]
        have := hH0 b.1 b.2 b.1
        linarith
      · rw [if_neg hab, zero_add]
        have hne' : b.1 ≠ a.1 := by
          intro h5
          apply hab
          refine Prod.ext h5 ?_
          rw [hb, h5, sub_self, add_zero]
        have hne : a.1 - b.1 ≠ 0 := fun h => hne' (sub_eq_zero.mp h).symm
        by_cases ha2 : a.2 = -a.1
        · have : D a = 0 := by simp only [hD]; rw [show rz f a = 0 by unfold rz; rw [if_pos ha2]]; simp
          rw [this, zero_mul, zero_mul]
          exact hH0 _ _ _
        by_cases hb2 : b.2 = -b.1
        · have : D b = 0 := by simp only [hD]; rw [show rz f b = 0 by unfold rz; rw [if_pos hb2]]; simp
          rw [this, mul_zero, zero_mul]
          exact hH0 _ _ _
        have hHe : H a.1 a.2 b.1 = 1 / 2 * ((sz f a.1 * sz f a.2 * (sz f b.1 * sz f b.2)) ^ 2 * sz f (a.1 - b.1) ^ 4
            + (sz f a.1 * sz f a.2 * (sz f b.1 * sz f b.2)) ^ 2 * |sz f a.1 * sz f a.2 * (sz f b.1 * sz f b.2)|) := by
          dsimp only [H]
          rw [← hb, if_neg]
          push Not
          exact ⟨hne', ha2, hb2⟩
        rw [hHe]
        have hs : ‖fh f (a.1 - b.1)‖ = sz f (a.1 - b.1) := by simp [sz, hne]
        rw [hs]
        set Qv := rz f a * rz f b with hQd
        have hQ0 : 0 ≤ Qv := mul_nonneg hra hrb
        set P := sz f a.1 * sz f a.2 * (sz f b.1 * sz f b.2) with hP
        have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
          (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
        have hQP : Qv ≤ P := mul_le_mul (rz_le f a) (rz_le f b) hrb (mul_nonneg (sz_nonneg f _) (sz_nonneg f _))
        have e2 : D a * D b = Qv ^ 2 * √Qv := by
          simp only [hD, hQd]
          rw [Real.sqrt_mul hra]
          ring
        rw [e2, abs_of_nonneg hP0]
        set z := sz f (a.1 - b.1) with hz
        have e3 : Qv ^ 2 * √Qv * z ^ 2 ≤ 1 / 2 * (Qv ^ 2 * z ^ 4 + Qv ^ 2 * Qv) := by
          have h6 := Real.sq_sqrt hQ0
          have h7 : 0 ≤ Qv ^ 2 * (z ^ 2 - √Qv) ^ 2 := by positivity
          nlinarith
        refine e3.trans ?_
        have h8 : Qv ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hQ0 hQP 2
        have h9 : Qv ^ 2 * z ^ 4 ≤ P ^ 2 * z ^ 4 := mul_le_mul_of_nonneg_right h8 (by positivity)
        have h10 : Qv ^ 2 * Qv ≤ P ^ 2 * P := mul_le_mul h8 hQP hQ0 (by positivity)
        linarith
    · rw [if_neg hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = 0 := by
        refine ph_ne h0 fun h => hb ?_
        rw [h]; abel
      rw [hΓ]
      have : 0 ≤ rz f a ^ 5 := pow_nonneg hra 5
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      split_ifs
      · exact this
      · exact le_rfl
  rw [h1]
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h3 a b).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ a (fun _ => rz f a ^ 5), if_pos (Finset.mem_univ _)]
  · refine le_trans (le_of_eq ?_) (triple_sum_joint (sz f) (sz_neg f) (by simp [sz]))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [H]

/-- the diagonal part before taking the maximum -/
lemma rz_sum_le' {f : G → ℝ} :
    ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 5 ≤
      ∑ c, sz f c ^ 4 * (sz f c ^ 2 * ((∑ χ, sz f χ ^ 4) - (sz f c ^ 2) ^ 2)) := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have h1 : ∀ p : AddChar G ℂ × AddChar G ℂ, rz f p ^ 5 =
      (sz f p.1 * sz f p.2) ^ 5 - (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0) := by
    intro p
    unfold rz
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ p : AddChar G ℂ × AddChar G ℂ, (sz f p.1 * sz f p.2) ^ 5 = (∑ χ, sz f χ ^ 5) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h3 : ∑ p : AddChar G ℂ × AddChar G ℂ, (if p.2 = -p.1 then (sz f p.1 * sz f p.2) ^ 5 else 0) =
      ∑ χ, sz f χ ^ 10 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sz_neg]
    ring
  have h4 : (∑ χ, sz f χ ^ 5) ^ 2 ≤ x * ∑ χ, sz f χ ^ 6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AddChar G ℂ)) (fun χ => sz f χ ^ 2)
      (fun χ => sz f χ ^ 3)
    have e1 : ∀ χ, sz f χ ^ 2 * sz f χ ^ 3 = sz f χ ^ 5 := fun χ => by ring
    have e2 : ∀ χ, (sz f χ ^ 2) ^ 2 = sz f χ ^ 4 := fun χ => by ring
    have e3 : ∀ χ, (sz f χ ^ 3) ^ 2 = sz f χ ^ 6 := fun χ => by ring
    simpa only [e1, e2, e3] using h
  rw [h2, h3]
  calc (∑ χ, sz f χ ^ 5) ^ 2 - ∑ χ, sz f χ ^ 10 ≤ x * ∑ χ, sz f χ ^ 6 - ∑ χ, sz f χ ^ 10 := by linarith
    _ = ∑ χ, sz f χ ^ 4 * (sz f χ ^ 2 * (x - (sz f χ ^ 2) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun χ _ => by ring

/-- **Pair part, joint second-order bound.** `Tr K^5 <= M^3 g x` when `t (x-t^2) + (x-t^2)^2 <= g` for `0 <= t`, `t^2 <= x`. -/
theorem pair_trace_le_joint {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g, f g ≤ M) {g : ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ ∑ χ, sz f χ ^ 4 →
      t * ((∑ χ, sz f χ ^ 4) - t ^ 2) + ((∑ χ, sz f χ ^ 4) - t ^ 2) ^ 2 ≤ g) :
    RCLike.re (((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) ^ (4 + 1)).trace ≤
      M ^ 3 * (g * ∑ χ, sz f χ ^ 4) := by
  have h1 := trace_gram_pow5_le (𝕜 := ℂ) (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)
    (rz f) (rz_nonneg f) (M := M) (fun F => wc_bessel h0 hM F) (JJ_posSemidef f) (fun F => JJ_ge f F) hM0
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (re_trace_JJ_sq_joint h0 hmean).trans ((add_le_add_left rz_sum_le' _).trans ?_)
  set x := ∑ χ, sz f χ ^ 4 with hx
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h2 : sz f c ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
    (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ c)
  have h3 := hg (sz f c ^ 2) (by positivity) (by calc (sz f c ^ 2) ^ 2 = sz f c ^ 4 := by ring
                                                   _ ≤ x := h2)
  have h4 : 0 ≤ sz f c ^ 4 := pow_nonneg (sz_nonneg f c) 4
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have e : (sz f c ^ 2) ^ 2 = sz f c ^ 4 := by ring
  rw [e] at h5 ⊢
  linarith

end joint

section density_425

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Part S before the numbers, with any bound `K` for the pair part.** -/
theorem small_x_general_K [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g, f g ≤ M) {K q u : ℝ} (hS : ∀ χ, sz f χ ≤ 1)
    (hKb : ∀ [DecidableEq (AddChar G ℂ)], RCLike.re (((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) ^ (4 + 1)).trace ≤ K)
    (hq : 0 ≤ q) (hu : 0 < u)
    (hD : 4 / 27 * (∑ χ, sz f χ ^ 4) * u ≤ 16 * q ^ 2)
    {s t lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hl : 0 < lam) :
    (1 + ∑ χ, sz f χ ^ 4) ^ 5
      - (((1 - s) ^ 4)⁻¹ * (3125 / 46656 * ∑ χ, sz f χ ^ 4)
        + ((1 - t) ^ 4)⁻¹ * K
        + ((s ^ 4)⁻¹ * lam ^ 5 + (t ^ 4)⁻¹ * (lam⁻¹) ^ 5) * ((4 / 27 * ∑ χ, sz f χ ^ 4) ^ 2 *
          (3 * q * (M - 1) + q / u ^ 2 * ∑ χ, sz f χ ^ 4))) ≤ t5 f := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  let κ := {ρ : AddChar G ℂ // ρ ≠ 0 ∧ fh f ρ ≠ 0}
  have hsκ : ∀ ρ : κ, sz f ρ.1 = ‖fh f ρ.1‖ := fun ρ => by simp [sz, ρ.2.1]
  have hsκ0 : ∀ ρ : κ, 0 < sz f ρ.1 := fun ρ => by rw [hsκ]; exact norm_pos_iff.mpr ρ.2.2
  let e : Matrix (G × G) κ ℂ := Matrix.of fun p ρ => zc f ρ.1 p
  let W : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ := Matrix.of fun p a => wc f a.1 a.2 p
  let r : AddChar G ℂ × AddChar G ℂ → ℝ := rz f
  have hr : ∀ p, 0 ≤ r p := rz_nonneg f
  have heF : ∀ (F : G × G → ℂ) (ρ : κ), (eᴴ *ᵥ F) ρ = star (zc f ρ.1) ⬝ᵥ F := fun F ρ => rfl
  have hWF : ∀ (F : G × G → ℂ) (p), (Wᴴ *ᵥ F) p = star (wc f p.1 p.2) ⬝ᵥ F := fun F p => rfl
  let a : κ → ℝ := fun ρ => sz f ρ.1 * (1 - sz f ρ.1)
  let β : κ → ℝ := fun ρ => ∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2
  let d : κ → ℝ := fun ρ => √(4 / 27 * x * sz f ρ.1)
  have hd : ∀ ρ, 0 < d ρ := by
    intro ρ
    have h1 : 0 < x := lt_of_lt_of_le (pow_pos (hsκ0 ρ) 4)
      (Finset.single_le_sum (f := fun χ => sz f χ ^ 4) (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ _))
    have := hsκ0 ρ
    exact Real.sqrt_pos.mpr (by positivity)
  have hd2 : ∀ ρ, d ρ ^ 2 = 4 / 27 * x * sz f ρ.1 := by
    intro ρ
    have := hsκ0 ρ
    exact Real.sq_sqrt (by positivity)
  -- the majorant
  have hTE : (TC f + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ)).PosSemidef := by
    refine posSemidef_of_qf ((TC_herm f).add ((posSemidef_self_mul_conjTranspose e).add
      (gram_posSemidef W r hr)).isHermitian) fun F => ?_
    have h1 : qf (e * eᴴ) F = ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 := by
      have h := qf_gram e (fun _ => 1) F
      have h2 : (diagonal (fun _ : κ => ((1 : ℝ) : ℂ))) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      have h3 : qf (e * diagonal (fun _ : κ => ((1 : ℝ) : ℂ)) * eᴴ) F = qf (e * eᴴ) F := by
        rw [h2, Matrix.mul_one]
      rw [← h3]
      refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
      rw [one_mul, heF]
    have h2 := qf_gram W r F
    have h3 : ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 =
        ∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0)
        (fun ρ => ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1))]
      have h4 : ∑ ρ : {ρ : AddChar G ℂ // ¬(ρ ≠ 0 ∧ fh f ρ ≠ 0)},
          ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 * (if ρ.1 = 0 then 0 else 1) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        by_cases h5 : ρ.1 = 0
        · simp [h5]
        · have h6 : fh f ρ.1 = 0 := by
            by_contra h7
            exact ρ.2 ⟨h5, h7⟩
          rw [zc_dot, h6]
          simp
      rw [h4, add_zero]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [if_neg ρ.2.1, mul_one]
    have h8 := T_add_E_nonneg hmean F
    rw [qf_add, qf_add, h1, h3]
    refine h8.trans (le_of_eq ?_)
    congr 2
    exact (Finset.sum_congr rfl fun p _ => by rw [hWF]; exact rz_wc f p F).trans h2.symm
  have he : eᴴ * e = diagonal (fun ρ => ((a ρ : ℝ) : ℂ)) := by
    ext ρ σ
    change star (zc f ρ.1) ⬝ᵥ zc f σ.1 = _
    by_cases h : ρ = σ
    · subst h
      rw [zc_self h0 hmean, diagonal_apply_eq, ← hsκ]
    · rw [zc_ne h0 (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
  have hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e = diagonal (fun ρ => ((β ρ : ℝ) : ℂ)) := by
    have h1 : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e =
        (Wᴴ * e)ᴴ * (diagonal (fun p => ((r p : ℝ) : ℂ)) * (Wᴴ * e)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ p (ρ : κ), (Wᴴ * e) p ρ = star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1 := fun p ρ => rfl
    rw [h1]
    ext ρ σ
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, diagonal_mul, h2]
    by_cases h : ρ = σ
    · subst h
      rw [diagonal_apply_eq]
      change _ = ((∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [diagonal_apply_ne _ h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h3 : p.1 - p.2 = ρ.1
      · rw [wc_zc_ne h0 (σ := σ.1) (fun h4 => h (Subtype.ext (h3.symm.trans h4)))]
        simp
      · rw [wc_zc_ne h0 h3]
        simp
  have hβ : ∀ ρ, β ρ ≤ d ρ ^ 2 := by
    intro ρ
    rw [hd2, hsκ]
    refine le_trans (le_of_eq ?_) (coupling_sum_le h0 ρ.1)
    exact Finset.sum_congr rfl fun p _ => (rz_wc f p _).symm
  have hy : 0 ≤ c4 f := by rw [sum_sz4 h0 hmean, ← hx]; linarith
  have hK : RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) ^ (4 + 1)).trace ≤ K := hKb
  have key := small_x_trace_bound_lam (TC_herm f) e W r a d β hTE hr hd he hc hβ
    (k := 4) (by decide) hK hs0 hs1 ht0 ht1 hl hy (ph f 0 0) (nsq_v0 h0 hmean) (le_of_eq (qf_v0 h0).symm)
  rw [re_trace_TC h0, sum_sz4 h0 hmean, ← hx] at key
  refine le_trans ?_ key
  -- the sums over the zero pairs
  have hsum : ∀ g : AddChar G ℂ → ℝ, (∀ χ, 0 ≤ g χ) → ∑ ρ : κ, g ρ.1 ≤ ∑ χ, g χ := by
    intro g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0) g]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ρ _ => hg _)
  have s1 : ∑ ρ, a ρ ^ (4 + 1) ≤ 3125 / 46656 * x := by
    refine le_trans (Finset.sum_le_sum fun ρ _ => zero_pair_scalar (sz_nonneg f ρ.1) (hS _)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4) (by norm_num)
  have s3 : ∑ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * (M - 1) + q / u ^ 2 * x) := by
    have h1 : ∀ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * sz f ρ.1 ^ 2 + q / u ^ 2 * sz f ρ.1 ^ 4) := by
      intro ρ
      have hs := hsκ0 ρ
      set σ := sz f ρ.1 with hσ
      have h2 : d ρ ≤ 3 * q + q * (σ / u) ^ 2 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hd2, ← hσ]
        have h3 : 4 / 27 * x * σ = 4 / 27 * x * u * (σ / u) := by field_simp
        have h4 : 0 ≤ σ / u := by positivity
        have h5 : 16 * q ^ 2 * (σ / u) ≤ (3 * q + q * (σ / u) ^ 2) ^ 2 := by
          have : (3 * q + q * (σ / u) ^ 2) ^ 2 - 16 * q ^ 2 * (σ / u) =
              q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by ring
          have h6 : 0 ≤ q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by positivity
          linarith
        rw [h3]
        exact (mul_le_mul_of_nonneg_right hD h4).trans h5
      have h3 : d ρ ^ (4 + 1) = (d ρ ^ 2) ^ 2 * d ρ := by ring
      rw [h3, hd2, ← hσ]
      calc (4 / 27 * x * σ) ^ 2 * d ρ ≤ (4 / 27 * x * σ) ^ 2 * (3 * q + q * (σ / u) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp
    refine (Finset.sum_le_sum fun ρ _ => h1 ρ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 := (hsum (fun χ => sz f χ ^ 2) fun χ => by positivity).trans (sum_sz2 h0 hmean hM)
    have h8 := hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4
    exact add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity)) (mul_le_mul_of_nonneg_left h8 (by positivity))
  have p1 : 0 ≤ ((1 - s) ^ 4)⁻¹ := by have : 0 < 1 - s := by linarith
                                      positivity
  have q1 := mul_le_mul_of_nonneg_left s1 p1
  have q3 := mul_le_mul_of_nonneg_left s3
    (by positivity : (0 : ℝ) ≤ (s ^ 4)⁻¹ * lam ^ 5 + (t ^ 4)⁻¹ * (lam⁻¹) ^ 5)
  linarith

/-- **Part S, density at least 4/25.** -/
theorem small_x_625 [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 25 / 4)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.0799) : 1 ≤ t5 f := by
  have h4 := sum_sz4 h0 hmean
  set x := ∑ χ, sz f χ ^ 4 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hx1 : x ≤ 0.0799 := by rw [h4] at hx; linarith
  have hS : ∀ χ, sz f χ ≤ 1 := by
    intro χ
    have h1 : sz f χ ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ χ)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (h1.trans (hx1.trans (by norm_num)))
  have hg : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ x → t * (x - t ^ 2) + (x - t ^ 2) ^ 2 ≤ 0.0122 := by
    intro t ht htx
    have h1 : t * (x - t ^ 2) ≤ t * (0.0799 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : (x - t ^ 2) ^ 2 ≤ (0.0799 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : t ≤ 0.2827 := by nlinarith
    nlinarith [mul_nonneg ht (sq_nonneg (t - 0.126)), sq_nonneg (t - 0.126),
      mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ 0.2827 - t)) (sq_nonneg (t - 0.126))]
  have key := small_x_general_K h0 hmean (M := 25 / 4) (by norm_num) h6 (K := (25 / 4) ^ 3 * (0.0122 * x)) (q := 0.00958) (u := 0.1234)
    hS (pair_trace_le_joint h0 hmean (by norm_num) h6 hg) (by norm_num) (by norm_num) (by rw [← hxdef]; nlinarith)
    (s := 2 / 5) (t := 2 / 25) (lam := 19 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hxdef] at key
  refine le_trans ?_ key
  have h7 : 1 + 5 * x + 10 * x ^ 2 ≤ (1 + x) ^ 5 := by nlinarith [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
  have h8 : x ^ 2 ≤ 0.0799 * x := by nlinarith
  have h9 : x ^ 3 ≤ 0.0799 * x ^ 2 := by nlinarith [mul_nonneg hx0 hx0]
  norm_num at h9 h8 ⊢
  nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 0.0799 - x)]

end density_425

section walks

variable {𝕜 : Type*} [RCLike 𝕜] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

omit [DecidableEq κ] [DecidableEq ι] in
lemma trace_two_blocks (A : Matrix κ κ 𝕜) (b : Matrix κ ι 𝕜) (c : Matrix ι κ 𝕜) (C : Matrix ι ι 𝕜) :
    (fromBlocks A b c C).trace = A.trace + C.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- the 32 closed walks of length 5 on two blocks -/
lemma trace_fromBlocks_pow5 (A : Matrix κ κ 𝕜) (b : Matrix κ ι 𝕜) (c : Matrix ι κ 𝕜) (C : Matrix ι ι 𝕜) :
    ((fromBlocks A b c C) ^ 5).trace = (A ^ 5).trace + (C ^ 5).trace
      + 5 * ((A * A * A * b * c).trace + (A * b * c * b * c).trace + (A * A * b * C * c).trace
        + (A * b * C * C * c).trace + (b * C * C * C * c).trace + (b * c * b * C * c).trace) := by
  have r1 : (A * A * b * c * A).trace = (A * A * A * b * c).trace := by
    have h : ((A * A * b * c) * (A)).trace = ((A) * (A * A * b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r2 : (A * b * c * A * A).trace = (A * A * A * b * c).trace := by
    have h : ((A * b * c) * (A * A)).trace = ((A * A) * (A * b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r3 : (b * c * A * A * A).trace = (A * A * A * b * c).trace := by
    have h : ((b * c) * (A * A * A)).trace = ((A * A * A) * (b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r4 : (c * A * A * A * b).trace = (A * A * A * b * c).trace := by
    have h : ((c) * (A * A * A * b)).trace = ((A * A * A * b) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r5 : (b * c * b * c * A).trace = (A * b * c * b * c).trace := by
    have h : ((b * c * b * c) * (A)).trace = ((A) * (b * c * b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r6 : (c * b * c * A * b).trace = (A * b * c * b * c).trace := by
    have h : ((c * b * c) * (A * b)).trace = ((A * b) * (c * b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r7 : (b * c * A * b * c).trace = (A * b * c * b * c).trace := by
    have h : ((b * c) * (A * b * c)).trace = ((A * b * c) * (b * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r8 : (c * A * b * c * b).trace = (A * b * c * b * c).trace := by
    have h : ((c) * (A * b * c * b)).trace = ((A * b * c * b) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r9 : (A * b * C * c * A).trace = (A * A * b * C * c).trace := by
    have h : ((A * b * C * c) * (A)).trace = ((A) * (A * b * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r10 : (b * C * c * A * A).trace = (A * A * b * C * c).trace := by
    have h : ((b * C * c) * (A * A)).trace = ((A * A) * (b * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r11 : (C * c * A * A * b).trace = (A * A * b * C * c).trace := by
    have h : ((C * c) * (A * A * b)).trace = ((A * A * b) * (C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r12 : (c * A * A * b * C).trace = (A * A * b * C * c).trace := by
    have h : ((c) * (A * A * b * C)).trace = ((A * A * b * C) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r13 : (b * C * C * c * A).trace = (A * b * C * C * c).trace := by
    have h : ((b * C * C * c) * (A)).trace = ((A) * (b * C * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r14 : (C * C * c * A * b).trace = (A * b * C * C * c).trace := by
    have h : ((C * C * c) * (A * b)).trace = ((A * b) * (C * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r15 : (C * c * A * b * C).trace = (A * b * C * C * c).trace := by
    have h : ((C * c) * (A * b * C)).trace = ((A * b * C) * (C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r16 : (c * A * b * C * C).trace = (A * b * C * C * c).trace := by
    have h : ((c) * (A * b * C * C)).trace = ((A * b * C * C) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r17 : (C * C * C * c * b).trace = (b * C * C * C * c).trace := by
    have h : ((C * C * C * c) * (b)).trace = ((b) * (C * C * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r18 : (C * C * c * b * C).trace = (b * C * C * C * c).trace := by
    have h : ((C * C * c) * (b * C)).trace = ((b * C) * (C * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r19 : (C * c * b * C * C).trace = (b * C * C * C * c).trace := by
    have h : ((C * c) * (b * C * C)).trace = ((b * C * C) * (C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r20 : (c * b * C * C * C).trace = (b * C * C * C * c).trace := by
    have h : ((c) * (b * C * C * C)).trace = ((b * C * C * C) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r21 : (c * b * C * c * b).trace = (b * c * b * C * c).trace := by
    have h : ((c * b * C * c) * (b)).trace = ((b) * (c * b * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r22 : (b * C * c * b * c).trace = (b * c * b * C * c).trace := by
    have h : ((b * C * c) * (b * c)).trace = ((b * c) * (b * C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r23 : (C * c * b * c * b).trace = (b * c * b * C * c).trace := by
    have h : ((C * c) * (b * c * b)).trace = ((b * c * b) * (C * c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  have r24 : (c * b * c * b * C).trace = (b * c * b * C * c).trace := by
    have h : ((c) * (b * c * b * C)).trace = ((b * c * b * C) * (c)).trace := Matrix.trace_mul_comm _ _
    simpa only [Matrix.mul_assoc] using h
  simp only [pow_succ, pow_zero, one_mul, fromBlocks_multiply, trace_two_blocks, Matrix.add_mul, Matrix.mul_add,
    trace_add, ← Matrix.mul_assoc]
  linear_combination r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12 + r13 + r14 + r15 + r16 + r17 + r18 + r19 + r20 + r21 + r22 + r23 + r24

/-- Young's inequality for three factors of total degree 5, in scaled form -/
lemma young5 {p q k : ℕ} (hpqk : p + q + k = 5) {a d m u v w : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    a ^ p * d ^ q * m ^ k ≤ u ^ p * v ^ q * w ^ k *
      ((p : ℝ) / 5 * (a ^ 5 / u ^ 5) + (q : ℝ) / 5 * (d ^ 5 / v ^ 5) + (k : ℝ) / 5 * (m ^ 5 / w ^ 5)) := by
  have hsum : (p : ℝ) / 5 + (q : ℝ) / 5 + (k : ℝ) / 5 = 1 := by
    have : (p : ℝ) + q + k = 5 := by exact_mod_cast hpqk
    linarith
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := (p : ℝ) / 5) (w₂ := (q : ℝ) / 5) (w₃ := (k : ℝ) / 5)
    (p₁ := (a / u) ^ 5) (p₂ := (d / v) ^ 5) (p₃ := (m / w) ^ 5)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hsum
  have e : ∀ (z : ℝ) (n : ℕ), 0 ≤ z → (z ^ 5) ^ ((n : ℝ) / 5) = z ^ n := by
    intro z n hz
    rw [← Real.rpow_natCast z 5, ← Real.rpow_mul hz, ← Real.rpow_natCast z n]
    congr 1
    push_cast
    ring
  rw [e _ p (by positivity), e _ q (by positivity), e _ k (by positivity)] at h
  have h2 : a ^ p * d ^ q * m ^ k = u ^ p * v ^ q * w ^ k * ((a / u) ^ p * (d / v) ^ q * (m / w) ^ k) := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
  rw [div_pow, div_pow, div_pow]

/-- the weighted double sums: `ω` has row and column sums at most `1` -/
lemma double_sum_le {p q k : ℕ} (hpqk : p + q + k = 5) {a d : κ → ℝ} {m : ι → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, 0 ≤ d j) (hm : ∀ i, 0 ≤ m i) {ω : κ → ι → ℝ} (h0 : ∀ j i, 0 ≤ ω j i)
    (h1 : ∀ j, ∑ i, ω j i ≤ 1) (h2 : ∀ i, ∑ j, ω j i ≤ 1) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ∑ j, ∑ i, a j ^ p * d j ^ q * m i ^ k * ω j i ≤ u ^ p * v ^ q * w ^ k *
      ((p : ℝ) / 5 * ((∑ j, a j ^ 5) / u ^ 5) + (q : ℝ) / 5 * ((∑ j, d j ^ 5) / v ^ 5)
        + (k : ℝ) / 5 * ((∑ i, m i ^ 5) / w ^ 5)) := by
  set c := u ^ p * v ^ q * w ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  have s1 : ∀ j i, a j ^ p * d j ^ q * m i ^ k * ω j i ≤
      c * ((p : ℝ) / 5 * (a j ^ 5 / u ^ 5) + (q : ℝ) / 5 * (d j ^ 5 / v ^ 5)) * ω j i
        + c * ((k : ℝ) / 5 * (m i ^ 5 / w ^ 5)) * ω j i := by
    intro j i
    have h := mul_le_mul_of_nonneg_right (young5 hpqk (ha j) (hd j) (hm i) hu hv hw) (h0 j i)
    refine h.trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => s1 j i).trans ?_
  simp only [Finset.sum_add_distrib]
  have t1 : ∑ j, ∑ i, c * ((p : ℝ) / 5 * (a j ^ 5 / u ^ 5) + (q : ℝ) / 5 * (d j ^ 5 / v ^ 5)) * ω j i ≤
      ∑ j, c * ((p : ℝ) / 5 * (a j ^ 5 / u ^ 5) + (q : ℝ) / 5 * (d j ^ 5 / v ^ 5)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    have := ha j; have := hd j
    exact mul_le_of_le_one_right (by positivity) (h1 j)
  have t2 : ∑ j, ∑ i, c * ((k : ℝ) / 5 * (m i ^ 5 / w ^ 5)) * ω j i ≤ ∑ i, c * ((k : ℝ) / 5 * (m i ^ 5 / w ^ 5)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    have := hm i
    exact mul_le_of_le_one_right (by positivity) (h2 i)
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

/-- `Re Tr (diag(p) (b X b*)) = sum_j p_j <y_j, X y_j>`, `y_j` the columns of `b*` -/
lemma re_trace_diag_mul (p : κ → ℝ) (b : Matrix κ ι 𝕜) (X : Matrix ι ι 𝕜) :
    RCLike.re (diagonal (fun j => ((p j : ℝ) : 𝕜)) * (b * X * bᴴ)).trace = ∑ j, p j * qf X (fun i => bᴴ i j) := by
  rw [trace, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, diagonal_mul, RCLike.re_ofReal_mul, qf]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, conjTranspose_apply, star_star, Matrix.mul_apply]
  rfl

/-- **Closed-walk bound** (S6 for all blocks at once). `E = [[diag a, b],[b*, C]]`, rows of `b` pairwise orthogonal
with `|b_j|^2 = β_j <= δ_j^2`. For any `u, v, w > 0`: `Tr E^5 <= c1 sum a^5 + c2 sum δ^5 + c3 Tr C^5` with the
partial derivatives of `Tr [[u,v],[v,w]]^5` as constants. -/
theorem walk_bound (a δ β : κ → ℝ) (ha : ∀ j, 0 ≤ a j) (hδ : ∀ j, 0 < δ j) (b : Matrix κ ι 𝕜)
    (hb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜))) (hβ : ∀ j, β j ≤ δ j ^ 2)
    {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) {u v w c1 c2 c3 : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : 1 + (3 * (u ^ 3 * v ^ 2) + u * v ^ 4 + 2 * (u ^ 2 * v ^ 2 * w) + u * v ^ 2 * w ^ 2) / u ^ 5 ≤ c1)
    (h2 : (2 * (u ^ 3 * v ^ 2) + 4 * (u * v ^ 4) + 2 * (u ^ 2 * v ^ 2 * w) + 2 * (u * v ^ 2 * w ^ 2)
      + 2 * (v ^ 2 * w ^ 3) + 4 * (v ^ 4 * w)) / v ^ 5 ≤ c2)
    (h3 : 1 + (u ^ 2 * v ^ 2 * w + 2 * (u * v ^ 2 * w ^ 2) + 3 * (v ^ 2 * w ^ 3) + v ^ 4 * w) / w ^ 5 ≤ c3) :
    RCLike.re ((fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ C) ^ 5).trace ≤
      c1 * ∑ j, a j ^ 5 + c2 * ∑ j, δ j ^ 5 + c3 * RCLike.re (C ^ 5).trace := by
  set A : Matrix κ κ 𝕜 := diagonal (fun j => ((a j : ℝ) : 𝕜)) with hA
  set y : κ → ι → 𝕜 := fun j i => bᴴ i j with hy
  set μ := hC.isHermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := hC.eigenvalues_nonneg
  set Ω : κ → ι → ℝ := fun j i => ‖star (ev hC.isHermitian i) ⬝ᵥ y j‖ ^ 2 with hΩ
  set ω : κ → ι → ℝ := fun j i => Ω j i / δ j ^ 2 with hω
  have hΩω : ∀ j i, Ω j i = δ j ^ 2 * ω j i := by
    intro j i
    have := hδ j
    simp only [hω]
    field_simp
  have hω0 : ∀ j i, 0 ≤ ω j i := fun j i => by simp only [hω, hΩ]; positivity
  have hyβ : ∀ j, nsq (y j) = β j := by
    intro j
    have h5 := congrFun (congrFun hb j) j
    rw [Matrix.mul_apply, diagonal_apply_eq] at h5
    have h6 : ((nsq (y j) : ℝ) : 𝕜) = ((β j : ℝ) : 𝕜) := by
      rw [← h5, nsq, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy]
      rw [conjTranspose_apply, norm_star, RCLike.star_def, RCLike.mul_conj]
      push_cast
      ring
    exact_mod_cast h6
  have hβ0 : ∀ j, 0 ≤ β j := fun j => by rw [← hyβ j]; exact nsq_nonneg _
  have hω1 : ∀ j, ∑ i, ω j i ≤ 1 := by
    intro j
    simp only [hω, hΩ]
    rw [← Finset.sum_div, nsq_expand, hyβ, div_le_one (pow_pos (hδ j) 2)]
    exact hβ j
  have hω2 : ∀ i, ∑ j, ω j i ≤ 1 := by
    intro i
    have h := bessel_of_diag bᴴ β (fun j => δ j ^ 2) (by rw [conjTranspose_conjTranspose]; exact hb)
      (fun j => pow_pos (hδ j) 2) hβ (ev hC.isHermitian i)
    rw [nsq_ev] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
    simp only [hω, hΩ]
    congr 2
    rw [conjTranspose_conjTranspose]
    have e1 : (b *ᵥ ev hC.isHermitian i) j = star (star (ev hC.isHermitian i) ⬝ᵥ y j) := by
      rw [star_dotProduct, dotProduct_comm]
      simp only [mulVec, dotProduct, hy, Pi.star_apply, conjTranspose_apply, star_star]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e1, norm_star]
  have hqf : ∀ j k, qf (C ^ k) (y j) = ∑ i, δ j ^ 2 * ω j i * μ i ^ k := by
    intro j k
    rw [qf_pow_expand hC.isHermitian]
    exact Finset.sum_congr rfl fun i _ => by rw [← hΩω]
  have hApow : ∀ k : ℕ, A ^ k = diagonal (fun j => ((a j ^ k : ℝ) : 𝕜)) := by
    intro k
    rw [hA, diagonal_pow]
    congr 1
    ext j
    simp
  have hA5 : RCLike.re (A ^ 5).trace = ∑ j, a j ^ 5 := by
    rw [hApow, trace, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [diag_apply, diagonal_apply_eq, RCLike.ofReal_re]
  have hC5 : RCLike.re (C ^ 5).trace = ∑ i, μ i ^ 5 := re_trace_pow hC.isHermitian 5
  have hdiagsum : ∀ p : κ → ℝ, RCLike.re (diagonal (fun j => ((p j : ℝ) : 𝕜))).trace = ∑ j, p j := by
    intro p
    rw [trace, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [diag_apply, diagonal_apply_eq, RCLike.ofReal_re]
  have dd : ∀ p q : κ → ℝ, diagonal (fun j => ((p j : ℝ) : 𝕜)) * diagonal (fun j => ((q j : ℝ) : 𝕜)) =
      diagonal (fun j => ((p j * q j : ℝ) : 𝕜)) := by
    intro p q
    rw [diagonal_mul_diagonal]
    congr 1
    ext j
    push_cast
    rfl
  -- the six kinds of mixed walks
  have w1 : RCLike.re (A * A * A * b * bᴴ).trace ≤ u ^ 3 * v ^ 2 * w ^ 0 *
      ((3 : ℕ) / 5 * ((∑ j, a j ^ 5) / u ^ 5) + (2 : ℕ) / 5 * ((∑ j, δ j ^ 5) / v ^ 5)
        + (0 : ℕ) / 5 * ((∑ i, μ i ^ 5) / w ^ 5)) := by
    have e : A * A * A * b * bᴴ = diagonal (fun j => ((a j * a j * a j * β j : ℝ) : 𝕜)) := by
      rw [Matrix.mul_assoc (A * A * A), hb, hA, dd, dd, dd]
    rw [e, hdiagsum]
    have h : ∑ j, a j * a j * a j * β j ≤ ∑ j, u ^ 3 * v ^ 2 * w ^ 0 *
        ((3 : ℕ) / 5 * (a j ^ 5 / u ^ 5) + (2 : ℕ) / 5 * (δ j ^ 5 / v ^ 5) + (0 : ℕ) / 5 * ((0 : ℝ) ^ 5 / w ^ 5)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := young5 (p := 3) (q := 2) (k := 0) rfl (ha j) (hδ j).le (le_refl (0 : ℝ)) hu hv hw
      refine le_trans ?_ h
      have h3 : 0 ≤ a j ^ 3 := pow_nonneg (ha j) 3
      nlinarith [mul_le_mul_of_nonneg_left (hβ j) h3]
    refine h.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    simp
  have w2 : RCLike.re (A * b * bᴴ * b * bᴴ).trace ≤ u ^ 1 * v ^ 4 * w ^ 0 *
      ((1 : ℕ) / 5 * ((∑ j, a j ^ 5) / u ^ 5) + (4 : ℕ) / 5 * ((∑ j, δ j ^ 5) / v ^ 5)
        + (0 : ℕ) / 5 * ((∑ i, μ i ^ 5) / w ^ 5)) := by
    have e : A * b * bᴴ * b * bᴴ = diagonal (fun j => ((a j * β j * β j : ℝ) : 𝕜)) := by
      rw [Matrix.mul_assoc (A * b * bᴴ), Matrix.mul_assoc A, hb, hA, dd, dd]
    rw [e, hdiagsum]
    have h : ∑ j, a j * β j * β j ≤ ∑ j, u ^ 1 * v ^ 4 * w ^ 0 *
        ((1 : ℕ) / 5 * (a j ^ 5 / u ^ 5) + (4 : ℕ) / 5 * (δ j ^ 5 / v ^ 5) + (0 : ℕ) / 5 * ((0 : ℝ) ^ 5 / w ^ 5)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := young5 (p := 1) (q := 4) (k := 0) rfl (ha j) (hδ j).le (le_refl (0 : ℝ)) hu hv hw
      refine le_trans ?_ h
      have h3 : β j * β j ≤ δ j ^ 2 * δ j ^ 2 := mul_le_mul (hβ j) (hβ j) (hβ0 j) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (ha j)
      calc a j * β j * β j = a j * (β j * β j) := by ring
        _ ≤ a j * (δ j ^ 2 * δ j ^ 2) := h4
        _ = a j ^ 1 * δ j ^ 4 * 0 ^ 0 := by ring
    refine h.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
    simp
  have gen : ∀ (p q k : ℕ) (hpqk : p + q + k = 5) (z : κ → ℝ) (X : ℝ), (∀ j, 0 ≤ z j) →
      (∀ j, z j * δ j ^ 2 ≤ a j ^ p * δ j ^ q) → X = ∑ j, z j * qf (C ^ k) (y j) → X ≤ u ^ p * v ^ q * w ^ k *
      ((p : ℝ) / 5 * ((∑ j, a j ^ 5) / u ^ 5) + (q : ℝ) / 5 * ((∑ j, δ j ^ 5) / v ^ 5)
        + (k : ℝ) / 5 * ((∑ i, μ i ^ 5) / w ^ 5)) := by
    intro p q k hpqk z X hz0 hz hX
    refine le_trans ?_ (double_sum_le hpqk ha (fun j => (hδ j).le) hμ0 hω0 hω1 hω2 hu hv hw)
    rw [hX]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hqf, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h5 : 0 ≤ μ i ^ k * ω j i := mul_nonneg (pow_nonneg (hμ0 i) k) (hω0 j i)
    calc z j * (δ j ^ 2 * ω j i * μ i ^ k) = z j * δ j ^ 2 * (μ i ^ k * ω j i) := by ring
      _ ≤ a j ^ p * δ j ^ q * (μ i ^ k * ω j i) := mul_le_mul_of_nonneg_right (hz j) h5
      _ = _ := by ring
  have w3 := gen 2 2 1 rfl (fun j => a j * a j) (RCLike.re (A * A * b * C * bᴴ).trace)
    (fun j => mul_nonneg (ha j) (ha j)) (fun j => le_of_eq (by ring)) (by
      rw [← re_trace_diag_mul, ← dd, ← hA, pow_one]
      simp only [Matrix.mul_assoc])
  have w4 := gen 1 2 2 rfl (fun j => a j) (RCLike.re (A * b * C * C * bᴴ).trace)
    (fun j => ha j) (fun j => le_of_eq (by ring)) (by
      rw [← re_trace_diag_mul, ← hA, sq]
      simp only [Matrix.mul_assoc])
  have w5 := gen 0 2 3 rfl (fun _ => 1) (RCLike.re (b * C * C * C * bᴴ).trace)
    (fun _ => zero_le_one) (fun j => le_of_eq (by ring)) (by
      rw [← re_trace_diag_mul]
      have : (diagonal (fun _ : κ => ((1 : ℝ) : 𝕜))) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [this, Matrix.one_mul, pow_succ, sq]
      simp only [Matrix.mul_assoc])
  have w6 := gen 0 4 1 rfl (fun j => β j) (RCLike.re (b * bᴴ * b * C * bᴴ).trace)
    hβ0 (fun j => by
      have h3 := mul_le_mul_of_nonneg_right (hβ j) (by positivity : (0 : ℝ) ≤ δ j ^ 2)
      calc β j * δ j ^ 2 ≤ δ j ^ 2 * δ j ^ 2 := h3
        _ = a j ^ 0 * δ j ^ 4 := by ring) (by
      rw [← re_trace_diag_mul, ← hb, pow_one]
      simp only [Matrix.mul_assoc])
  have hE : RCLike.re ((fromBlocks A b bᴴ C) ^ 5).trace = ∑ j, a j ^ 5 + ∑ i, μ i ^ 5
      + 5 * (RCLike.re (A * A * A * b * bᴴ).trace + RCLike.re (A * b * bᴴ * b * bᴴ).trace
        + RCLike.re (A * A * b * C * bᴴ).trace + RCLike.re (A * b * C * C * bᴴ).trace
        + RCLike.re (b * C * C * C * bᴴ).trace + RCLike.re (b * bᴴ * b * C * bᴴ).trace) := by
    rw [trace_fromBlocks_pow5, map_add, map_add, hA5, hC5]
    congr 1
    have h5 : (5 : 𝕜) = ((5 : ℝ) : 𝕜) := by push_cast; rfl
    rw [h5, RCLike.re_ofReal_mul]
    simp only [map_add]
  rw [hE, hC5]
  set SA := ∑ j, a j ^ 5 with hSA
  set SD := ∑ j, δ j ^ 5 with hSD
  set SC := ∑ i, μ i ^ 5 with hSC
  have hSA0 : 0 ≤ SA := Finset.sum_nonneg fun j _ => pow_nonneg (ha j) 5
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg fun j _ => pow_nonneg (hδ j).le 5
  have hSC0 : 0 ≤ SC := Finset.sum_nonneg fun i _ => pow_nonneg (hμ0 i) 5
  have k1 := mul_le_mul_of_nonneg_right h1 hSA0
  have k2 := mul_le_mul_of_nonneg_right h2 hSD0
  have k3 := mul_le_mul_of_nonneg_right h3 hSC0
  push_cast at w1 w2 w3 w4 w5 w6
  refine le_trans ?_ (add_le_add (add_le_add k1 k2) k3)
  have fin : (1 + (3 * (u ^ 3 * v ^ 2) + u * v ^ 4 + 2 * (u ^ 2 * v ^ 2 * w) + u * v ^ 2 * w ^ 2) / u ^ 5) * SA
      + (2 * (u ^ 3 * v ^ 2) + 4 * (u * v ^ 4) + 2 * (u ^ 2 * v ^ 2 * w) + 2 * (u * v ^ 2 * w ^ 2)
      + 2 * (v ^ 2 * w ^ 3) + 4 * (v ^ 4 * w)) / v ^ 5 * SD
      + (1 + (u ^ 2 * v ^ 2 * w + 2 * (u * v ^ 2 * w ^ 2) + 3 * (v ^ 2 * w ^ 3) + v ^ 4 * w) / w ^ 5) * SC
      = SA + SC + 5 * (u ^ 3 * v ^ 2 * w ^ 0 * (3 / 5 * (SA / u ^ 5) + 2 / 5 * (SD / v ^ 5) + 0 / 5 * (SC / w ^ 5))
        + u ^ 1 * v ^ 4 * w ^ 0 * (1 / 5 * (SA / u ^ 5) + 4 / 5 * (SD / v ^ 5) + 0 / 5 * (SC / w ^ 5))
        + u ^ 2 * v ^ 2 * w ^ 1 * (2 / 5 * (SA / u ^ 5) + 2 / 5 * (SD / v ^ 5) + 1 / 5 * (SC / w ^ 5))
        + u ^ 1 * v ^ 2 * w ^ 2 * (1 / 5 * (SA / u ^ 5) + 2 / 5 * (SD / v ^ 5) + 2 / 5 * (SC / w ^ 5))
        + u ^ 0 * v ^ 2 * w ^ 3 * (0 / 5 * (SA / u ^ 5) + 2 / 5 * (SD / v ^ 5) + 3 / 5 * (SC / w ^ 5))
        + u ^ 0 * v ^ 4 * w ^ 1 * (0 / 5 * (SA / u ^ 5) + 4 / 5 * (SD / v ^ 5) + 1 / 5 * (SC / w ^ 5))) := by
    ring
  rw [fin]
  linarith

end walks

section density_320

section matrixpart

variable {𝕜 : Type*} [RCLike 𝕜] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- all matrix steps of part S with the closed-walk bound and any bound `K` for the pair part -/
theorem small_x_trace_bound_walk {T : Matrix n n 𝕜} (hT : T.IsHermitian)
    (e : Matrix n κ 𝕜) (W : Matrix n ι 𝕜) (r : ι → ℝ) (a δ β : κ → ℝ)
    (hTE : (T + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ)).PosSemidef)
    (hr : ∀ p, 0 ≤ r p) (hδ : ∀ j, 0 < δ j)
    (he : eᴴ * e = diagonal (fun j => ((a j : ℝ) : 𝕜)))
    (hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) * e = diagonal (fun j => ((β j : ℝ) : 𝕜)))
    (hβ : ∀ j, β j ≤ δ j ^ 2) {K : ℝ}
    (hK : RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ) ^ 5).trace ≤ K)
    {u v w c1 c2 c3 : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : 1 + (3 * (u ^ 3 * v ^ 2) + u * v ^ 4 + 2 * (u ^ 2 * v ^ 2 * w) + u * v ^ 2 * w ^ 2) / u ^ 5 ≤ c1)
    (h2 : (2 * (u ^ 3 * v ^ 2) + 4 * (u * v ^ 4) + 2 * (u ^ 2 * v ^ 2 * w) + 2 * (u * v ^ 2 * w ^ 2)
      + 2 * (v ^ 2 * w ^ 3) + 4 * (v ^ 4 * w)) / v ^ 5 ≤ c2)
    (h3 : 1 + (u ^ 2 * v ^ 2 * w + 2 * (u * v ^ 2 * w ^ 2) + 3 * (v ^ 2 * w ^ 3) + v ^ 4 * w) / w ^ 5 ≤ c3)
    {y : ℝ} (hy : 0 ≤ y) (z : n → 𝕜) (hz : nsq z = 1) (hyz : y ≤ qf T z) :
    y ^ 5 - (c1 * ∑ j, a j ^ 5 + c2 * ∑ j, δ j ^ 5 + c3 * K) ≤ RCLike.re (T ^ 5).trace := by
  have hE : (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ).PosSemidef :=
    (posSemidef_self_mul_conjTranspose e).add (gram_posSemidef W r hr)
  have h1' := le_trace_pow hT hE hTE (by decide : Odd 5) hy z hz hyz
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, diagonal_conjTranspose]
    congr 1
    ext p
    simp
  have hQQ : Q * Q = diagonal (fun p => ((r p : ℝ) : 𝕜)) := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    ext p
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr p)]
  set V : Matrix n ι 𝕜 := W * Q with hV
  have hVV : V * Vᴴ = W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ := by
    rw [hV, conjTranspose_mul, hQH, ← hQQ]
    simp only [Matrix.mul_assoc]
  set b : Matrix κ ι 𝕜 := eᴴ * V with hb
  have hbH : bᴴ = Vᴴ * e := by rw [hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hbb : b * bᴴ = diagonal (fun j => ((β j : ℝ) : 𝕜)) := by
    rw [← hc, ← hVV, hbH, hb]
    simp only [Matrix.mul_assoc]
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    have h1 : (eᴴ * e).PosSemidef := posSemidef_conjTranspose_mul_self e
    have h2 := h1.diag_nonneg (i := j)
    rw [he, diagonal_apply_eq] at h2
    exact (RCLike.ofReal_nonneg (K := 𝕜)).mp h2
  have h2' : e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Wᴴ = fromCols e V * (fromCols e V)ᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hVV]
  have h3' : (fromCols e V)ᴴ * fromCols e V =
      fromBlocks (diagonal (fun j => ((a j : ℝ) : 𝕜))) b bᴴ (Vᴴ * V) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, he, hbH]
  have h4 : RCLike.re ((Vᴴ * V) ^ 5).trace ≤ K := by
    rw [trace_mul_pow_comm _ _ (by decide : 5 ≠ 0), hVV]
    exact hK
  rw [h2', trace_mul_pow_comm _ _ (by decide : 5 ≠ 0), h3'] at h1'
  have h5 := walk_bound a δ β ha hδ b hbb hβ (posSemidef_conjTranspose_mul_self V) hu hv hw h1 h2 h3
  have h6 : 0 ≤ c3 := le_trans (by positivity) h3
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  linarith

end matrixpart

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Part S before the numbers, closed-walk version, any bound `K` for the pair part.** -/
theorem small_x_general_W [DecidableEq G] {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ g, f g ≤ M) {K q u : ℝ} (hS : ∀ χ, sz f χ ≤ 1)
    (hKb : ∀ [DecidableEq (AddChar G ℂ)], RCLike.re (((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) ^ (4 + 1)).trace ≤ K)
    (hq : 0 ≤ q) (hu : 0 < u)
    (hD : 4 / 27 * (∑ χ, sz f χ ^ 4) * u ≤ 16 * q ^ 2)
    {v1 v2 v3 c1 c2 c3 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3)
    (h1 : 1 + (3 * (v1 ^ 3 * v2 ^ 2) + v1 * v2 ^ 4 + 2 * (v1 ^ 2 * v2 ^ 2 * v3) + v1 * v2 ^ 2 * v3 ^ 2) / v1 ^ 5 ≤ c1)
    (h2 : (2 * (v1 ^ 3 * v2 ^ 2) + 4 * (v1 * v2 ^ 4) + 2 * (v1 ^ 2 * v2 ^ 2 * v3) + 2 * (v1 * v2 ^ 2 * v3 ^ 2)
      + 2 * (v2 ^ 2 * v3 ^ 3) + 4 * (v2 ^ 4 * v3)) / v2 ^ 5 ≤ c2)
    (h3 : 1 + (v1 ^ 2 * v2 ^ 2 * v3 + 2 * (v1 * v2 ^ 2 * v3 ^ 2) + 3 * (v2 ^ 2 * v3 ^ 3) + v2 ^ 4 * v3) / v3 ^ 5 ≤ c3) :
    (1 + ∑ χ, sz f χ ^ 4) ^ 5
      - (c1 * (3125 / 46656 * ∑ χ, sz f χ ^ 4) + c3 * K
        + c2 * ((4 / 27 * ∑ χ, sz f χ ^ 4) ^ 2 *
          (3 * q * (M - 1) + q / u ^ 2 * ∑ χ, sz f χ ^ 4))) ≤ t5 f := by
  classical
  set x := ∑ χ, sz f χ ^ 4 with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  let κ := {ρ : AddChar G ℂ // ρ ≠ 0 ∧ fh f ρ ≠ 0}
  have hsκ : ∀ ρ : κ, sz f ρ.1 = ‖fh f ρ.1‖ := fun ρ => by simp [sz, ρ.2.1]
  have hsκ0 : ∀ ρ : κ, 0 < sz f ρ.1 := fun ρ => by rw [hsκ]; exact norm_pos_iff.mpr ρ.2.2
  let e : Matrix (G × G) κ ℂ := Matrix.of fun p ρ => zc f ρ.1 p
  let W : Matrix (G × G) (AddChar G ℂ × AddChar G ℂ) ℂ := Matrix.of fun p a => wc f a.1 a.2 p
  let r : AddChar G ℂ × AddChar G ℂ → ℝ := rz f
  have hr : ∀ p, 0 ≤ r p := rz_nonneg f
  have heF : ∀ (F : G × G → ℂ) (ρ : κ), (eᴴ *ᵥ F) ρ = star (zc f ρ.1) ⬝ᵥ F := fun F ρ => rfl
  have hWF : ∀ (F : G × G → ℂ) (p), (Wᴴ *ᵥ F) p = star (wc f p.1 p.2) ⬝ᵥ F := fun F p => rfl
  let a : κ → ℝ := fun ρ => sz f ρ.1 * (1 - sz f ρ.1)
  let β : κ → ℝ := fun ρ => ∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2
  let d : κ → ℝ := fun ρ => √(4 / 27 * x * sz f ρ.1)
  have hd : ∀ ρ, 0 < d ρ := by
    intro ρ
    have h1 : 0 < x := lt_of_lt_of_le (pow_pos (hsκ0 ρ) 4)
      (Finset.single_le_sum (f := fun χ => sz f χ ^ 4) (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ _))
    have := hsκ0 ρ
    exact Real.sqrt_pos.mpr (by positivity)
  have hd2 : ∀ ρ, d ρ ^ 2 = 4 / 27 * x * sz f ρ.1 := by
    intro ρ
    have := hsκ0 ρ
    exact Real.sq_sqrt (by positivity)
  -- the majorant
  have hTE : (TC f + (e * eᴴ + W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ)).PosSemidef := by
    refine posSemidef_of_qf ((TC_herm f).add ((posSemidef_self_mul_conjTranspose e).add
      (gram_posSemidef W r hr)).isHermitian) fun F => ?_
    have h1 : qf (e * eᴴ) F = ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 := by
      have h := qf_gram e (fun _ => 1) F
      have h2 : (diagonal (fun _ : κ => ((1 : ℝ) : ℂ))) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      have h3 : qf (e * diagonal (fun _ : κ => ((1 : ℝ) : ℂ)) * eᴴ) F = qf (e * eᴴ) F := by
        rw [h2, Matrix.mul_one]
      rw [← h3]
      refine h.trans (Finset.sum_congr rfl fun ρ _ => ?_)
      rw [one_mul, heF]
    have h2 := qf_gram W r F
    have h3 : ∑ ρ : κ, ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 =
        ∑ ρ : AddChar G ℂ, ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0)
        (fun ρ => ‖star (zc f ρ) ⬝ᵥ F‖ ^ 2 * (if ρ = 0 then 0 else 1))]
      have h4 : ∑ ρ : {ρ : AddChar G ℂ // ¬(ρ ≠ 0 ∧ fh f ρ ≠ 0)},
          ‖star (zc f ρ.1) ⬝ᵥ F‖ ^ 2 * (if ρ.1 = 0 then 0 else 1) = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        by_cases h5 : ρ.1 = 0
        · simp [h5]
        · have h6 : fh f ρ.1 = 0 := by
            by_contra h7
            exact ρ.2 ⟨h5, h7⟩
          rw [zc_dot, h6]
          simp
      rw [h4, add_zero]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [if_neg ρ.2.1, mul_one]
    have h8 := T_add_E_nonneg hmean F
    rw [qf_add, qf_add, h1, h3]
    refine h8.trans (le_of_eq ?_)
    congr 2
    exact (Finset.sum_congr rfl fun p _ => by rw [hWF]; exact rz_wc f p F).trans h2.symm
  have he : eᴴ * e = diagonal (fun ρ => ((a ρ : ℝ) : ℂ)) := by
    ext ρ σ
    change star (zc f ρ.1) ⬝ᵥ zc f σ.1 = _
    by_cases h : ρ = σ
    · subst h
      rw [zc_self h0 hmean, diagonal_apply_eq, ← hsκ]
    · rw [zc_ne h0 (fun h' => h (Subtype.ext h')), diagonal_apply_ne _ h]
  have hc : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e = diagonal (fun ρ => ((β ρ : ℝ) : ℂ)) := by
    have h1 : eᴴ * (W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) * e =
        (Wᴴ * e)ᴴ * (diagonal (fun p => ((r p : ℝ) : ℂ)) * (Wᴴ * e)) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ p (ρ : κ), (Wᴴ * e) p ρ = star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1 := fun p ρ => rfl
    rw [h1]
    ext ρ σ
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, diagonal_mul, h2]
    by_cases h : ρ = σ
    · subst h
      rw [diagonal_apply_eq]
      change _ = ((∑ p : AddChar G ℂ × AddChar G ℂ, r p * ‖star (wc f p.1 p.2) ⬝ᵥ zc f ρ.1‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    · rw [diagonal_apply_ne _ h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h3 : p.1 - p.2 = ρ.1
      · rw [wc_zc_ne h0 (σ := σ.1) (fun h4 => h (Subtype.ext (h3.symm.trans h4)))]
        simp
      · rw [wc_zc_ne h0 h3]
        simp
  have hβ : ∀ ρ, β ρ ≤ d ρ ^ 2 := by
    intro ρ
    rw [hd2, hsκ]
    refine le_trans (le_of_eq ?_) (coupling_sum_le h0 ρ.1)
    exact Finset.sum_congr rfl fun p _ => (rz_wc f p _).symm
  have hy : 0 ≤ c4 f := by rw [sum_sz4 h0 hmean, ← hx]; linarith
  have hK : RCLike.re ((W * diagonal (fun p => ((r p : ℝ) : ℂ)) * Wᴴ) ^ (4 + 1)).trace ≤ K := hKb
  have key := small_x_trace_bound_walk (TC_herm f) e W r a d β hTE hr hd he hc hβ
    hK hv1 hv2 hv3 h1 h2 h3 hy (ph f 0 0) (nsq_v0 h0 hmean) (le_of_eq (qf_v0 h0).symm)
  have hTC : RCLike.re (TC f ^ 5).trace = t5 f := re_trace_TC h0
  rw [hTC, sum_sz4 h0 hmean, ← hx] at key
  refine le_trans ?_ key
  -- the sums over the zero pairs
  have hsum : ∀ g : AddChar G ℂ → ℝ, (∀ χ, 0 ≤ g χ) → ∑ ρ : κ, g ρ.1 ≤ ∑ χ, g χ := by
    intro g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun ρ : AddChar G ℂ => ρ ≠ 0 ∧ fh f ρ ≠ 0) g]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun ρ _ => hg _)
  have s1 : ∑ ρ, a ρ ^ (4 + 1) ≤ 3125 / 46656 * x := by
    refine le_trans (Finset.sum_le_sum fun ρ _ => zero_pair_scalar (sz_nonneg f ρ.1) (hS _)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4) (by norm_num)
  have s3 : ∑ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * (M - 1) + q / u ^ 2 * x) := by
    have h1 : ∀ ρ, d ρ ^ (4 + 1) ≤ (4 / 27 * x) ^ 2 * (3 * q * sz f ρ.1 ^ 2 + q / u ^ 2 * sz f ρ.1 ^ 4) := by
      intro ρ
      have hs := hsκ0 ρ
      set σ := sz f ρ.1 with hσ
      have h2 : d ρ ≤ 3 * q + q * (σ / u) ^ 2 := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [hd2, ← hσ]
        have h3 : 4 / 27 * x * σ = 4 / 27 * x * u * (σ / u) := by field_simp
        have h4 : 0 ≤ σ / u := by positivity
        have h5 : 16 * q ^ 2 * (σ / u) ≤ (3 * q + q * (σ / u) ^ 2) ^ 2 := by
          have : (3 * q + q * (σ / u) ^ 2) ^ 2 - 16 * q ^ 2 * (σ / u) =
              q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by ring
          have h6 : 0 ≤ q ^ 2 * ((σ / u - 1) ^ 2 * ((σ / u + 1) ^ 2 + 8)) := by positivity
          linarith
        rw [h3]
        exact (mul_le_mul_of_nonneg_right hD h4).trans h5
      have h3 : d ρ ^ (4 + 1) = (d ρ ^ 2) ^ 2 * d ρ := by ring
      rw [h3, hd2, ← hσ]
      calc (4 / 27 * x * σ) ^ 2 * d ρ ≤ (4 / 27 * x * σ) ^ 2 * (3 * q + q * (σ / u) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by field_simp
    refine (Finset.sum_le_sum fun ρ _ => h1 ρ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 := (hsum (fun χ => sz f χ ^ 2) fun χ => by positivity).trans (sum_sz2 h0 hmean hM)
    have h8 := hsum (fun χ => sz f χ ^ 4) fun χ => pow_nonneg (sz_nonneg f χ) 4
    exact add_le_add (mul_le_mul_of_nonneg_left h7 (by positivity)) (mul_le_mul_of_nonneg_left h8 (by positivity))
  have p1 : 0 ≤ c1 := le_trans (by positivity) h1
  have p2 : 0 ≤ c2 := le_trans (by positivity) h2
  have q1 := mul_le_mul_of_nonneg_left s1 p1
  have q3 := mul_le_mul_of_nonneg_left s3 p2
  linarith

/-- the numbers for M = 20/3, for a bound `g` of `t (x - t^2) + (x - t^2)^2` -/
theorem small_x_667_aux [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 20 / 3)
    (hmean : ∑ g, f g = Fintype.card G) {g : ℝ} (hx1 : ∑ χ, sz f χ ^ 4 ≤ 0.0932)
    (hg : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ ∑ χ, sz f χ ^ 4 →
      t * ((∑ χ, sz f χ ^ 4) - t ^ 2) + ((∑ χ, sz f χ ^ 4) - t ^ 2) ^ 2 ≤ g)
    (hfin : (0.1912 + 327.2 * g) * (∑ χ, sz f χ ^ 4) + 4.518 * (∑ χ, sz f χ ^ 4) ^ 2 ≤
      5 * (∑ χ, sz f χ ^ 4) + 10 * (∑ χ, sz f χ ^ 4) ^ 2) : 1 ≤ t5 f := by
  set x := ∑ χ, sz f χ ^ 4 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hg0 : 0 ≤ g := by
    have := hg 0 le_rfl (by simpa using hx0)
    nlinarith [sq_nonneg x]
  have hS : ∀ χ, sz f χ ≤ 1 := by
    intro χ
    have h1 : sz f χ ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ χ)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (h1.trans (hx1.trans (by norm_num)))
  have key := small_x_general_W h0 hmean (M := 20 / 3) (by norm_num) h6 (K := (20 / 3) ^ 3 * (g * x)) (q := 0.01053)
    (u := 0.1282) hS (pair_trace_le_joint h0 hmean (by norm_num) h6 hg) (by norm_num) (by norm_num)
    (by rw [← hxdef]; nlinarith) (v1 := 0.5824) (v2 := 0.2176) (v3 := 1.3606) (c1 := 2.8535) (c2 := 862.2) (c3 := 1.1041)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hxdef] at key
  refine le_trans ?_ key
  have h7 : 1 + 5 * x + 10 * x ^ 2 ≤ (1 + x) ^ 5 := by
    nlinarith [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
  have h8 : (4 / 27 * x) ^ 2 * (3 * 0.01053 * (20 / 3 - 1) + 0.01053 / 0.1282 ^ 2 * x) ≤ 0.00524 * x ^ 2 := by
    have h9 : 3 * 0.01053 * (20 / 3 - 1) + 0.01053 / 0.1282 ^ 2 * x ≤ 0.23873 := by
      norm_num
      nlinarith
    calc (4 / 27 * x) ^ 2 * (3 * 0.01053 * (20 / 3 - 1) + 0.01053 / 0.1282 ^ 2 * x) ≤ (4 / 27 * x) ^ 2 * 0.23873 :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg x]
  have h10 : 0 ≤ g * x := mul_nonneg hg0 hx0
  have h11 : 1.1041 * ((20 / 3) ^ 3 * (g * x)) ≤ 327.2 * g * x := by
    norm_num
    nlinarith
  nlinarith

/-- **Part S, density at least 3/20.** -/
theorem small_x_667 [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 20 / 3)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.0932) : 1 ≤ t5 f := by
  have h4 := sum_sz4 h0 hmean
  have hx0 : 0 ≤ ∑ χ, sz f χ ^ 4 := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hx1 : ∑ χ, sz f χ ^ 4 ≤ 0.0932 := by rw [h4] at hx; linarith
  by_cases h7 : ∑ χ, sz f χ ^ 4 ≤ 0.07
  · refine small_x_667_aux f h0 h6 hmean (g := 0.0123) hx1 ?_ ?_
    · intro t ht htx
      set x := ∑ χ, sz f χ ^ 4
      have h3 : t ≤ 0.2646 := by nlinarith
      have h1 : t * (x - t ^ 2) ≤ t * (0.07 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
      have h2 : (x - t ^ 2) ^ 2 ≤ (0.07 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg ht (sq_nonneg (t - 0.12)), sq_nonneg (t - 0.12),
        mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ 0.2646 - t)) (sq_nonneg (t - 0.12))]
    · nlinarith [sq_nonneg (∑ χ, sz f χ ^ 4)]
  · refine small_x_667_aux f h0 h6 hmean (g := 0.01576) hx1 ?_ ?_
    · intro t ht htx
      set x := ∑ χ, sz f χ ^ 4
      have h3 : t ≤ 0.3053 := by nlinarith
      have h1 : t * (x - t ^ 2) ≤ t * (0.0932 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
      have h2 : (x - t ^ 2) ^ 2 ≤ (0.0932 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg ht (sq_nonneg (t - 0.1341)), sq_nonneg (t - 0.1341),
        mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ 0.3053 - t)) (sq_nonneg (t - 0.1341))]
    · push Not at h7
      nlinarith [sq_nonneg (∑ χ, sz f χ ^ 4)]

end density_320

section spectral_lin

/-! ### Two-moment bound for the pair part (Lemma A'): `Tr C^5 <= C' sum r_a^5 + L sum_{a≠b} r_a^4 r_b |Γ_ab|^2` -/

variable {𝕜 : Type*} [RCLike 𝕜] {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]

omit [DecidableEq n] [Fintype n] in
/-- diagonal entries of powers in the eigenbasis -/
lemma diag_pow_expand {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) (a : ι) (k : ℕ) :
    ∑ j, ‖ev hX j a‖ ^ 2 * (hX.eigenvalues j) ^ k = RCLike.re ((X ^ k) a a) := by
  have h := qf_pow_expand hX (Pi.single a (1 : 𝕜)) k
  have hs : star (Pi.single a (1 : 𝕜) : ι → 𝕜) = Pi.single a 1 := by
    ext i
    by_cases hi : i = a <;> simp [Pi.single_apply, hi]
  have h1 : qf (X ^ k) (Pi.single a (1 : 𝕜)) = RCLike.re ((X ^ k) a a) := by
    rw [qf, hs, mulVec_single_one, single_one_dotProduct]
    rfl
  rw [← h1, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_single_one, Pi.star_apply, norm_star]

/-- **Two-moment bound.** Unit columns `F_a`, `F F* <= M`, weights `r_a >= 0`. If the polynomial inequality `hP` holds, then
`Tr (sum r_a |F_a><F_a|)^5 <= C' sum r_a^5 + L sum_{a≠b} r_a^4 r_b |<F_a,F_b>|^2`. -/
theorem trace_gram_pow5_lin (F : Matrix n ι 𝕜) (r : ι → ℝ) (hr : ∀ p, 0 ≤ r p) {M : ℝ}
    (hB : ∀ v : n → 𝕜, ∑ p, ‖(Fᴴ *ᵥ v) p‖ ^ 2 ≤ M * nsq v) {κ L D C' : ℝ} (hκ : 0 ≤ κ)
    (hP : ∀ r c : ℝ, 0 ≤ r → 0 ≤ c → (1 + κ * M) * r * c ^ 5 ≤
      κ * c ^ 6 + r * (L * r ^ 3 * (c - r) ^ 2 + D * r ^ 4 * (c - r) + C' * r ^ 5))
    (h1 : ∀ a, (Fᴴ * F) a a = 1) :
    RCLike.re ((F * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Fᴴ) ^ 5).trace ≤
      (C' - L) * ∑ a, r a ^ 5 + L * ∑ a, ∑ b, r a ^ 4 * r b * ‖(Fᴴ * F) a b‖ ^ 2 := by
  set Q : Matrix ι ι 𝕜 := diagonal (fun p => ((√(r p) : ℝ) : 𝕜)) with hQ
  have hQQ : Q * Q = diagonal (fun p => ((r p : ℝ) : 𝕜)) := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    ext p
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hr p)]
  have hQH : Qᴴ = Q := by
    rw [hQ, diagonal_conjTranspose]
    congr 1
    ext p
    simp
  set V : Matrix n ι 𝕜 := F * Q with hV
  have hVV : V * Vᴴ = F * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Fᴴ := by
    rw [hV, conjTranspose_mul, hQH, ← hQQ]
    simp only [Matrix.mul_assoc]
  set C : Matrix ι ι 𝕜 := Vᴴ * V with hCdef
  have hC : C.PosSemidef := posSemidef_conjTranspose_mul_self V
  have hCab : ∀ a b, C a b = ((√(r a) * √(r b) : ℝ) : 𝕜) * (Fᴴ * F) a b := by
    intro a b
    have h2 : C = Q * (Fᴴ * F) * Q := by
      rw [hCdef, hV, conjTranspose_mul, hQH]
      simp only [Matrix.mul_assoc]
    rw [h2, hQ, mul_diagonal, diagonal_mul]
    push_cast
    ring
  set μ := hC.isHermitian.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := hC.eigenvalues_nonneg
  set u : ι → ι → 𝕜 := fun i => ev hC.isHermitian i with hu
  have key : ∀ i, μ i ^ 5 ≤ ∑ a, ‖u i a‖ ^ 2 *
      (L * r a ^ 3 * (μ i - r a) ^ 2 + D * r a ^ 4 * (μ i - r a) + C' * r a ^ 5) := by
    intro i
    have hCu : C *ᵥ u i = ((μ i : ℝ) : 𝕜) • u i := by
      have h2 := pow_mulVec_ev hC.isHermitian i 1
      simpa using h2
    have hq1 : qf C (u i) = μ i := by
      have h2 := qf_pow_ev hC.isHermitian i 1
      simpa using h2
    have hus : ∑ a, ‖u i a‖ ^ 2 = 1 := nsq_ev hC.isHermitian i
    have hc0 : 0 ≤ μ i := hμ0 i
    generalize μ i = c at *
    rcases hc0.eq_or_lt with h0 | h0
    · subst h0
      have hz := hP 1 0 zero_le_one le_rfl
      have h6 : 0 ≤ L - D + C' := by norm_num at hz; linarith
      rw [show (0 : ℝ) ^ 5 = 0 by norm_num]
      refine Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) ?_
      have h5 := mul_nonneg h6 (pow_nonneg (hr a) 5)
      calc (0 : ℝ) ≤ (L - D + C') * r a ^ 5 := h5
        _ = _ := by ring
    · set g := V *ᵥ u i with hg
      have hgn : nsq g = c := by
        have e2 : star (u i) ⬝ᵥ C *ᵥ u i = star g ⬝ᵥ g := by
          rw [hCdef, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
        have e3 : qf C (u i) = nsq g := by rw [qf, e2, star_dot_self, RCLike.ofReal_re]
        rw [← e3, hq1]
      have hm : ∀ a, c ^ 2 * ‖u i a‖ ^ 2 = r a * ‖(Fᴴ *ᵥ g) a‖ ^ 2 := by
        intro a
        have e1 : (Vᴴ *ᵥ g) a = ((√(r a) : ℝ) : 𝕜) * (Fᴴ *ᵥ g) a := by
          rw [hV, conjTranspose_mul, hQH, ← mulVec_mulVec, hQ, mulVec_diagonal]
        have e2 : (Vᴴ *ᵥ g) a = ((c : ℝ) : 𝕜) * u i a := by
          rw [hg, mulVec_mulVec, ← hCdef, hCu]
          rfl
        have e3 : ‖((c : ℝ) : 𝕜) * u i a‖ ^ 2 = ‖((√(r a) : ℝ) : 𝕜) * (Fᴴ *ᵥ g) a‖ ^ 2 := by rw [← e2, e1]
        rw [norm_mul, norm_mul, mul_pow, mul_pow, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs,
          Real.sq_sqrt (hr a)] at e3
        exact e3
      have hms : ∑ a, ‖(Fᴴ *ᵥ g) a‖ ^ 2 ≤ M * c := by
        have h2 := hB g
        rwa [hgn] at h2
      have hrm : ∑ a, r a * ‖(Fᴴ *ᵥ g) a‖ ^ 2 = c ^ 2 := by
        rw [← Finset.sum_congr rfl fun a _ => hm a, ← Finset.mul_sum, hus, mul_one]
      have hk : c ^ 2 * c ^ 5 ≤ c ^ 2 * ∑ a, ‖u i a‖ ^ 2 *
          (L * r a ^ 3 * (c - r a) ^ 2 + D * r a ^ 4 * (c - r a) + C' * r a ^ 5) := by
        rw [Finset.mul_sum]
        have e4 : ∀ a, (1 + κ * M) * c ^ 5 * (r a * ‖(Fᴴ *ᵥ g) a‖ ^ 2) - κ * c ^ 6 * ‖(Fᴴ *ᵥ g) a‖ ^ 2 ≤
            c ^ 2 * (‖u i a‖ ^ 2 * (L * r a ^ 3 * (c - r a) ^ 2 + D * r a ^ 4 * (c - r a) + C' * r a ^ 5)) := by
          intro a
          have h2 := mul_le_mul_of_nonneg_right (hP (r a) c (hr a) h0.le) (sq_nonneg ‖(Fᴴ *ᵥ g) a‖)
          have h3 : c ^ 2 * (‖u i a‖ ^ 2 * (L * r a ^ 3 * (c - r a) ^ 2 + D * r a ^ 4 * (c - r a) + C' * r a ^ 5)) =
              r a * ‖(Fᴴ *ᵥ g) a‖ ^ 2 * (L * r a ^ 3 * (c - r a) ^ 2 + D * r a ^ 4 * (c - r a) + C' * r a ^ 5) := by
            rw [← hm a]; ring
          rw [h3]
          linarith
        refine le_trans ?_ (Finset.sum_le_sum fun a _ => e4 a)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrm]
        have h2 := mul_le_mul_of_nonneg_left hms (by positivity : 0 ≤ κ * c ^ 6)
        linarith
      exact le_of_mul_le_mul_left hk (by positivity)
  have e0 : RCLike.re ((F * diagonal (fun p => ((r p : ℝ) : 𝕜)) * Fᴴ) ^ 5).trace = ∑ i, μ i ^ 5 := by
    rw [← hVV, trace_mul_pow_comm _ _ (by decide : 5 ≠ 0)]
    exact re_trace_pow hC.isHermitian 5
  rw [e0]
  refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have s0 : ∑ i, ‖u i a‖ ^ 2 * μ i ^ 0 = 1 := by
    rw [diag_pow_expand hC.isHermitian a 0]
    simp
  have s1 : ∑ i, ‖u i a‖ ^ 2 * μ i ^ 1 = r a := by
    rw [diag_pow_expand hC.isHermitian a 1, pow_one, hCab, h1, mul_one, RCLike.ofReal_re, Real.mul_self_sqrt (hr a)]
  have s2 : ∑ i, ‖u i a‖ ^ 2 * μ i ^ 2 = ∑ b, r a * r b * ‖(Fᴴ * F) a b‖ ^ 2 := by
    rw [diag_pow_expand hC.isHermitian a 2, sq, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h5 : C b a = star (C a b) := (hC.isHermitian.apply b a).symm
    have h6 : C a b * star (C a b) = ((‖C a b‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
    rw [h5, h6, RCLike.ofReal_re, hCab, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, mul_pow,
      Real.sq_sqrt (hr a), Real.sq_sqrt (hr b)]
  have e5 : ∀ i, ‖u i a‖ ^ 2 * (L * r a ^ 3 * (μ i - r a) ^ 2 + D * r a ^ 4 * (μ i - r a) + C' * r a ^ 5) =
      L * r a ^ 3 * (‖u i a‖ ^ 2 * μ i ^ 2) + (D * r a ^ 4 - 2 * L * r a ^ 4) * (‖u i a‖ ^ 2 * μ i ^ 1)
        + (L * r a ^ 5 - D * r a ^ 5 + C' * r a ^ 5) * (‖u i a‖ ^ 2 * μ i ^ 0) := by
    intro i; ring
  simp only [e5]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s0, s1, s2]
  have e6 : L * r a ^ 3 * ∑ b, r a * r b * ‖(Fᴴ * F) a b‖ ^ 2 = L * ∑ b, r a ^ 4 * r b * ‖(Fᴴ * F) a b‖ ^ 2 := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e6]
  ring

/-- the triple sum of the cross terms -/
lemma cross_sum_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] (F : A → ℝ)
    (hn : ∀ χ, F (-χ) = F χ) :
    ∑ α, ∑ β, ∑ γ, (if β = -α then 0 else F α * F β) * (1 / 4 * ((F γ - if γ = α then F α else 0)
      + (F (β + (γ - α)) - if γ = α then F β else 0) + 2 * (F (α - γ) - if γ = 0 then F α else 0))) =
      ∑ c, F c * ((∑ χ, F χ) - F c) ^ 2 := by
  set x := ∑ χ, F χ with hx
  have h1 : ∀ α β, ∑ γ, F (β + (γ - α)) = x := fun α β =>
    Equiv.sum_comp ((Equiv.subRight α).trans (Equiv.addLeft β)) F
  have h2 : ∀ α, ∑ γ, F (α - γ) = x := fun α => Equiv.sum_comp (Equiv.subLeft α) F
  have h3 : ∀ α β, ∑ γ, (if β = -α then 0 else F α * F β) * (1 / 4 * ((F γ - if γ = α then F α else 0)
      + (F (β + (γ - α)) - if γ = α then F β else 0) + 2 * (F (α - γ) - if γ = 0 then F α else 0))) =
      3 / 4 * ((if β = -α then 0 else F α * F β) * (x - F α)) + 1 / 4 * ((if β = -α then 0 else F α * F β) * (x - F β)) := by
    intro α β
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, ← hx]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 : ∀ α, ∑ β, (if β = -α then 0 else F α * F β) = F α * (x - F α) := by
    intro α
    have : ∀ β, (if β = -α then 0 else F α * F β) = F α * F β - if β = -α then F α * F β else 0 := by
      intro β; split_ifs <;> ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (-α) (fun β => F α * F β),
      if_pos (Finset.mem_univ _), hn, ← hx]
    ring
  have h5 : ∑ α, ∑ β, (if β = -α then 0 else F α * F β) * (x - F α) = ∑ c, F c * (x - F c) ^ 2 := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul, h4]
    ring
  have h6 : ∑ α, ∑ β, (if β = -α then 0 else F α * F β) * (x - F β) = ∑ c, F c * (x - F c) ^ 2 := by
    rw [Finset.sum_comm, ← h5]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have h7 : (α = -β) ↔ (β = -α) := by
      constructor <;> · intro h; rw [h, neg_neg]
    simp only [h7, mul_comm (F β)]
  rw [h5, h6]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `sum_{a,b} r_a^4 r_b |<φ_a,φ_b>|^2 <= sum_a r_a^5 + sum_c F_c (x - F_c)^2` -/
lemma cross_rz_le {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] :
    ∑ a : AddChar G ℂ × AddChar G ℂ, ∑ b, rz f a ^ 4 * rz f b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 ≤
      ∑ a : AddChar G ℂ × AddChar G ℂ, rz f a ^ 5 +
        ∑ c, sz f c ^ 4 * ((∑ χ, sz f χ ^ 4) - sz f c ^ 4) ^ 2 := by
  have h2 : ∀ a b : AddChar G ℂ × AddChar G ℂ, ((PH f)ᴴ * PH f) a b = star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 :=
    fun a b => rfl
  set F : AddChar G ℂ → ℝ := fun χ => sz f χ ^ 4 with hF
  have hF0 : ∀ χ, 0 ≤ F χ := fun χ => pow_nonneg (sz_nonneg f χ) 4
  let T : AddChar G ℂ → AddChar G ℂ → AddChar G ℂ → ℝ := fun α β γ =>
    (if β = -α then 0 else F α * F β) * (1 / 4 * ((F γ - if γ = α then F α else 0)
      + (F (β + (γ - α)) - if γ = α then F β else 0) + 2 * (F (α - γ) - if γ = 0 then F α else 0)))
  have hT0 : ∀ α β γ, 0 ≤ T α β γ := by
    intro α β γ
    have t1 : 0 ≤ F γ - if γ = α then F α else 0 := by
      split_ifs with h
      · rw [h, sub_self]
      · rw [sub_zero]; exact hF0 _
    have t2 : 0 ≤ F (β + (γ - α)) - if γ = α then F β else 0 := by
      split_ifs with h
      · rw [h, sub_self, add_zero, sub_self]
      · rw [sub_zero]; exact hF0 _
    have t3 : 0 ≤ F (α - γ) - if γ = 0 then F α else 0 := by
      split_ifs with h
      · rw [h, sub_zero, sub_self]
      · rw [sub_zero]; exact hF0 _
    have t4 : 0 ≤ if β = -α then 0 else F α * F β := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hF0 _) (hF0 _)
    exact mul_nonneg t4 (by linarith)
  have h3 : ∀ a b : AddChar G ℂ × AddChar G ℂ, rz f a ^ 4 * rz f b * ‖((PH f)ᴴ * PH f) a b‖ ^ 2 ≤
      (if b = a then rz f a ^ 5 else 0) + (if b.2 = a.2 + (b.1 - a.1) then T a.1 a.2 b.1 else 0) := by
    intro a b
    have hra := rz_nonneg f a
    have hrb := rz_nonneg f b
    rw [h2]
    by_cases hb : b.2 = a.2 + (b.1 - a.1)
    · rw [if_pos hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = fh f (a.1 - b.1) :=
        ph_eq h0 (by rw [hb]; abel)
      rw [hΓ]
      by_cases hab : b = a
      · subst hab
        rw [if_pos rfl, sub_self, fh_zero hmean, norm_one]
        have := hT0 b.1 b.2 b.1
        calc rz f b ^ 4 * rz f b * 1 ^ 2 = rz f b ^ 5 := by ring
          _ ≤ _ := by linarith
      · rw [if_neg hab, zero_add]
        have hne' : b.1 ≠ a.1 := by
          intro h5
          apply hab
          refine Prod.ext h5 ?_
          rw [hb, h5, sub_self, add_zero]
        have hne : a.1 - b.1 ≠ 0 := fun h => hne' (sub_eq_zero.mp h).symm
        by_cases ha2 : a.2 = -a.1
        · have : rz f a = 0 := by unfold rz; rw [if_pos ha2]
          rw [this]
          simpa using hT0 a.1 a.2 b.1
        by_cases hb1 : b.1 = 0
        · have : rz f b = 0 := by
            refine le_antisymm ((rz_le f b).trans (le_of_eq ?_)) hrb
            rw [hb1]; simp [sz]
          rw [this]
          simpa using hT0 a.1 a.2 b.1
        have hTe : T a.1 a.2 b.1 = F a.1 * F a.2 * (1 / 4 * (F b.1 + F b.2 + 2 * F (a.1 - b.1))) := by
          dsimp only [T]
          rw [if_neg ha2, if_neg hne', if_neg hb1, ← hb]
          simp only [if_neg hne', sub_zero]
        rw [hTe]
        have hs : ‖fh f (a.1 - b.1)‖ = sz f (a.1 - b.1) := by simp [sz, hne]
        rw [hs]
        have g1 : rz f a ^ 4 ≤ F a.1 * F a.2 := by
          calc rz f a ^ 4 ≤ (sz f a.1 * sz f a.2) ^ 4 := pow_le_pow_left₀ hra (rz_le f a) 4
            _ = _ := by simp only [hF]; ring
        have g2 : rz f b * sz f (a.1 - b.1) ^ 2 ≤ 1 / 4 * (F b.1 + F b.2 + 2 * F (a.1 - b.1)) := by
          have g3 := mul_le_mul_of_nonneg_right (rz_le f b) (sq_nonneg (sz f (a.1 - b.1)))
          refine g3.trans ?_
          simp only [hF]
          nlinarith [sq_nonneg (sz f b.1 * sz f b.2 - sz f (a.1 - b.1) ^ 2), sq_nonneg (sz f b.1 ^ 2 - sz f b.2 ^ 2)]
        calc rz f a ^ 4 * rz f b * sz f (a.1 - b.1) ^ 2 = rz f a ^ 4 * (rz f b * sz f (a.1 - b.1) ^ 2) := by ring
          _ ≤ F a.1 * F a.2 * (1 / 4 * (F b.1 + F b.2 + 2 * F (a.1 - b.1))) :=
              mul_le_mul g1 g2 (mul_nonneg hrb (sq_nonneg _)) (mul_nonneg (hF0 _) (hF0 _))
    · rw [if_neg hb]
      have hΓ : star (ph f a.1 a.2) ⬝ᵥ ph f b.1 b.2 = 0 := by
        refine ph_ne h0 fun h => hb ?_
        rw [h]; abel
      rw [hΓ]
      have : 0 ≤ rz f a ^ 5 := pow_nonneg hra 5
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      split_ifs
      · exact this
      · exact le_rfl
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h3 a b).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ a (fun _ => rz f a ^ 5), if_pos (Finset.mem_univ _)]
  · refine Eq.trans ?_ (cross_sum_eq F (fun χ => by simp only [hF, sz_neg]))
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [T]

/-- `sum r_a |w_a><w_a| <= sum r_a |φ_a><φ_a|` -/
lemma RR_ge (f : G → ℝ) [DecidableEq (AddChar G ℂ)] (F : G × G → ℂ) :
    qf ((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) F ≤
      qf (PH f * diagonal (fun a => ((rz f a : ℝ) : ℂ)) * (PH f)ᴴ) F := by
  set D : AddChar G ℂ × AddChar G ℂ → ℝ := fun a => rz f a with hD
  have hD0 : ∀ a, 0 ≤ D a := fun a => rz_nonneg f a
  have h0 : qf (PH f * diagonal (fun a => ((rz f a : ℝ) : ℂ)) * (PH f)ᴴ) F =
      ∑ a : AddChar G ℂ × AddChar G ℂ, D a * ‖star (ph f a.1 a.2) ⬝ᵥ F‖ ^ 2 := qf_gram (PH f) D F
  have h00 : qf ((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) F =
      ∑ a : AddChar G ℂ × AddChar G ℂ, D a * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 :=
    qf_gram (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) D F
  rw [h0, h00]
  let e : AddChar G ℂ × AddChar G ℂ ≃ AddChar G ℂ × AddChar G ℂ :=
    ⟨fun p => (-p.2, -p.1), fun p => (-p.2, -p.1), fun p => by simp, fun p => by simp⟩
  have hDe : ∀ a, D (e a) = D a := fun a => rz_swap f a
  have h1 : ∀ a : AddChar G ℂ × AddChar G ℂ, D a * ‖star (wc f a.1 a.2) ⬝ᵥ F‖ ^ 2 ≤
      1 / 2 * (D a * ‖star (ph f a.1 a.2) ⬝ᵥ F‖ ^ 2)
        + 1 / 2 * (D (e a) * ‖star (ph f (e a).1 (e a).2) ⬝ᵥ F‖ ^ 2) := by
    intro p
    rw [hDe, wc_dot]
    set a := star (ph f p.1 p.2) ⬝ᵥ F
    set b := star (ph f (-p.2) (-p.1)) ⬝ᵥ F
    change _ ≤ 1 / 2 * (D p * ‖a‖ ^ 2) + 1 / 2 * (D p * ‖b‖ ^ 2)
    have h2 : ‖a - eps f p.1 * eps f p.2 * b‖ ≤ ‖a‖ + ‖b‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, eps_norm, eps_norm, one_mul, one_mul]
    have h3 : ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 1 / 4 * ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2 ≤ 1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    calc D p * (1 / 4 * ‖a - eps f p.1 * eps f p.2 * b‖ ^ 2) ≤ D p * (1 / 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (hD0 p)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Equiv.sum_comp e (fun p => D p * ‖star (ph f p.1 p.2) ⬝ᵥ F‖ ^ 2)]
  ring

/-- **Pair part, two-moment bound.** `Tr K^5 <= g x` when `C' t (x-t^2) + L (x-t^2)^2 <= g` for `0 <= t`, `t^2 <= x`. -/
theorem pair_trace_le_lin {f : G → ℝ} (h0 : ∀ g, 0 ≤ f g) (hmean : ∑ g, f g = Fintype.card G)
    [DecidableEq (AddChar G ℂ)] [DecidableEq G] {M : ℝ} (hM : ∀ g, f g ≤ M) {κ L D C' g : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hC : 0 ≤ C')
    (hP : ∀ r c : ℝ, 0 ≤ r → 0 ≤ c → (1 + κ * M) * r * c ^ 5 ≤
      κ * c ^ 6 + r * (L * r ^ 3 * (c - r) ^ 2 + D * r ^ 4 * (c - r) + C' * r ^ 5))
    (hg : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ ∑ χ, sz f χ ^ 4 →
      C' * (t * ((∑ χ, sz f χ ^ 4) - t ^ 2)) + L * ((∑ χ, sz f χ ^ 4) - t ^ 2) ^ 2 ≤ g) :
    RCLike.re (((Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) *
        diagonal (fun a => ((rz f a : ℝ) : ℂ)) *
        (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p)ᴴ) ^ (4 + 1)).trace ≤
      g * ∑ χ, sz f χ ^ 4 := by
  have h1 := trace_pow_mono (k := 4 + 1) (gram_posSemidef (𝕜 := ℂ)
      (Matrix.of fun (p : G × G) (a : AddChar G ℂ × AddChar G ℂ) => wc f a.1 a.2 p) (rz f) (rz_nonneg f)).isHermitian
    (gram_posSemidef (𝕜 := ℂ) (PH f) (rz f) (rz_nonneg f)) (fun v => RR_ge f v) (by decide)
  have h2 := trace_gram_pow5_lin (𝕜 := ℂ) (PH f) (rz f) (rz_nonneg f) (M := M) (fun v => ph_bessel h0 hM v) hκ hP
    (fun a => by
      have e1 : ((PH f)ᴴ * PH f) a a = star (ph f a.1 a.2) ⬝ᵥ ph f a.1 a.2 := rfl
      rw [e1, ph_eq h0 (by abel), sub_self, fh_zero hmean])
  refine h1.trans (h2.trans ?_)
  have h3 := mul_le_mul_of_nonneg_left (cross_rz_le h0 hmean) hL
  have h4 := mul_le_mul_of_nonneg_left (rz_sum_le' (f := f)) hC
  set x := ∑ χ, sz f χ ^ 4 with hx
  have h5 : C' * ∑ c, sz f c ^ 4 * (sz f c ^ 2 * (x - (sz f c ^ 2) ^ 2)) + L * ∑ c, sz f c ^ 4 * (x - sz f c ^ 4) ^ 2 ≤
      g * x := by
    rw [hx, Finset.mul_sum, Finset.mul_sum, ← hx, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h6 : sz f c ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ c)
    have h7 := hg (sz f c ^ 2) (by positivity) (by calc (sz f c ^ 2) ^ 2 = sz f c ^ 4 := by ring
                                                     _ ≤ x := h6)
    have h8 : 0 ≤ sz f c ^ 4 := pow_nonneg (sz_nonneg f c) 4
    have h9 := mul_le_mul_of_nonneg_left h7 h8
    have e : (sz f c ^ 2) ^ 2 = sz f c ^ 4 := by ring
    rw [e] at h9 ⊢
    linarith
  linarith

end spectral_lin

section density_seventh

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- the polynomial certificate for M = 7: double roots at `z = 7` and `z = 7/12` -/
lemma cert_seven (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c) :
    (1 + 207 / 514 * 7) * r * c ^ 5 ≤
      207 / 514 * c ^ 6 + r * (408 * r ^ 3 * (c - r) ^ 2 + 342 * r ^ 4 * (c - r) + 72 * r ^ 5) := by
  have t1 : 0 ≤ ((c - 7 * r) * (c - 7 / 12 * r)) ^ 2 * (c ^ 2 + 2353 / 414 * (c * r)
      + (91 / 6 * (2353 / 414) - 8281 / 144 - 49 / 6) * r ^ 2) := by
    have h1 : (0 : ℝ) ≤ 91 / 6 * (2353 / 414) - 8281 / 144 - 49 / 6 := by norm_num
    have h2 : 0 ≤ c * r := mul_nonneg hc hr
    have h3 : 0 ≤ (91 / 6 * (2353 / 414) - 8281 / 144 - 49 / 6 : ℝ) * r ^ 2 := mul_nonneg h1 (sq_nonneg r)
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have t2 : 0 ≤ r ^ 4 * (c - r) ^ 2 := by positivity
  have t3 : 0 ≤ r ^ 6 := by positivity
  have t4 : 0 ≤ r ^ 4 * (c - r + r) ^ 2 := by positivity
  have t5 : 0 ≤ r ^ 4 * (2 * (c - r) + r) ^ 2 := by positivity
  have t6 : 0 ≤ r ^ 5 * c := by positivity
  nlinarith [t1, t2, t3, t4, t5, t6]

/-- the numbers for M = 7, for a bound `g` of `72 t (x - t^2) + 408 (x - t^2)^2` -/
theorem small_x_7_aux [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 7)
    (hmean : ∑ g, f g = Fintype.card G) {g : ℝ} (hx1 : ∑ χ, sz f χ ^ 4 ≤ 0.105)
    (hg : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ ∑ χ, sz f χ ^ 4 →
      72 * (t * ((∑ χ, sz f χ ^ 4) - t ^ 2)) + 408 * ((∑ χ, sz f χ ^ 4) - t ^ 2) ^ 2 ≤ g)
    (hfin : (0.2043 + 1.1151 * g) * (∑ χ, sz f χ ^ 4) + 4.4521 * (∑ χ, sz f χ ^ 4) ^ 2 ≤
      5 * (∑ χ, sz f χ ^ 4) + 10 * (∑ χ, sz f χ ^ 4) ^ 2) : 1 ≤ t5 f := by
  set x := ∑ χ, sz f χ ^ 4 with hxdef
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hg0 : 0 ≤ g := by
    have := hg 0 le_rfl (by simpa using hx0)
    nlinarith [sq_nonneg x]
  have hS : ∀ χ, sz f χ ≤ 1 := by
    intro χ
    have h1 : sz f χ ^ 4 ≤ x := Finset.single_le_sum (f := fun χ => sz f χ ^ 4)
      (fun χ _ => pow_nonneg (sz_nonneg f χ) 4) (Finset.mem_univ χ)
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) (h1.trans (hx1.trans (by norm_num)))
  have key := small_x_general_W h0 hmean (M := 7) (by norm_num) h6 (K := g * x) (q := 0.01134)
    (u := 0.1322) hS (pair_trace_le_lin h0 hmean h6 (κ := 207 / 514) (L := 408) (D := 342) (C' := 72)
      (by norm_num) (by norm_num) (by norm_num) cert_seven hg) (by norm_num) (by norm_num)
    (by rw [← hxdef]; nlinarith) (v1 := 0.4283) (v2 := 0.1682) (v3 := 1) (c1 := 3.05) (c2 := 744.5) (c3 := 1.1151)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← hxdef] at key
  refine le_trans ?_ key
  have h7 : 1 + 5 * x + 10 * x ^ 2 ≤ (1 + x) ^ 5 := by
    nlinarith [pow_nonneg hx0 2, pow_nonneg hx0 3, pow_nonneg hx0 4, pow_nonneg hx0 5]
  have h8 : (4 / 27 * x) ^ 2 * (3 * 0.01134 * (7 - 1) + 0.01134 / 0.1322 ^ 2 * x) ≤ 0.00598 * x ^ 2 := by
    have h9 : 3 * 0.01134 * (7 - 1) + 0.01134 / 0.1322 ^ 2 * x ≤ 0.2724 := by
      norm_num
      nlinarith
    calc (4 / 27 * x) ^ 2 * (3 * 0.01134 * (7 - 1) + 0.01134 / 0.1322 ^ 2 * x) ≤ (4 / 27 * x) ^ 2 * 0.2724 :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg x]
  have h10 : 0 ≤ g * x := mul_nonneg hg0 hx0
  nlinarith

/-- **Part S, density at least 1/7.** -/
theorem small_x_7 [DecidableEq G] (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 7)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.105) : 1 ≤ t5 f := by
  have h4 := sum_sz4 h0 hmean
  have hx0 : 0 ≤ ∑ χ, sz f χ ^ 4 := Finset.sum_nonneg fun χ _ => pow_nonneg (sz_nonneg f χ) 4
  have hx1 : ∑ χ, sz f χ ^ 4 ≤ 0.105 := by rw [h4] at hx; linarith
  by_cases h7 : ∑ χ, sz f χ ^ 4 ≤ 0.1
  · refine small_x_7_aux f h0 h6 hmean (g := 4.25) hx1 ?_ ?_
    · intro t ht htx
      set x := ∑ χ, sz f χ ^ 4
      have h3 : t ≤ 0.3163 := by nlinarith
      have h1 : t * (x - t ^ 2) ≤ t * (0.1 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
      have h2 : (x - t ^ 2) ^ 2 ≤ (0.1 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg ht (sq_nonneg (t - 0.0425)), sq_nonneg (t - 0.0425),
        mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ 0.3163 - t)) (sq_nonneg (t - 0.0425))]
    · nlinarith [sq_nonneg (∑ χ, sz f χ ^ 4)]
  · refine small_x_7_aux f h0 h6 hmean (g := 4.67) hx1 ?_ ?_
    · intro t ht htx
      set x := ∑ χ, sz f χ ^ 4
      have h3 : t ≤ 0.3241 := by nlinarith
      have h1 : t * (x - t ^ 2) ≤ t * (0.105 - t ^ 2) := mul_le_mul_of_nonneg_left (by linarith) ht
      have h2 : (x - t ^ 2) ^ 2 ≤ (0.105 - t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg ht (sq_nonneg (t - 0.0425)), sq_nonneg (t - 0.0425),
        mul_nonneg (mul_nonneg ht (by linarith : (0 : ℝ) ≤ 0.3241 - t)) (sq_nonneg (t - 0.0425))]
    · push Not at h7
      nlinarith [sq_nonneg (∑ χ, sz f χ ^ 4)]

end density_seventh

end Green12Trace



/-!
Part L (large x), abstract operator step.
I finite, w a probability vector on I, K a symmetric nonnegative kernel, T = K * diag w, h = T 1, D = diag h.
Hypotheses:
 hP : 3T + D is positive on L^2(w)                     (three sums of squares in the kernel case)
 hC : sum_q K(p,q)^2 w(q) <= M^2 h(p)
 hA : h(p)^4 <= (T^3)(p,p)/w(p)                         (C4 Cauchy-Schwarz in the kernel case)
Conclusion: 9y^6 + 100y^5 - M^2 y^4 <= 108 Tr T^5 with y = <1,T1>.
-/

open Finset Matrix

namespace Green12Density5

section Abstract

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- the quadratic form of `3T + D` at `F - c` -/
theorem lin_bound (K : Matrix I I ℝ) (w h : I → ℝ) (y : ℝ)
    (hKs : ∀ p q, K p q = K q p)
    (hh : ∀ p, h p = ∑ q, K p q * w q) (hy : y = ∑ p, w p * h p)
    (hP : ∀ F : I → ℝ, 0 ≤ 3 * ∑ p, ∑ q, w p * F p * (K p q * (w q * F q))
      + ∑ p, w p * h p * F p ^ 2) (F : I → ℝ) (c : ℝ) :
    8 * c * (∑ p, w p * h p * F p) - 4 * c ^ 2 * y ≤
      3 * ∑ p, ∑ q, w p * F p * (K p q * (w q * F q)) + ∑ p, w p * h p * F p ^ 2 := by
  have h1 := hP (fun p => F p - c)
  have e1 : ∑ p, ∑ q, w p * F p * (K p q * w q) = ∑ p, w p * h p * F p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, ← hh p]; ring
  have e2 : ∑ p, ∑ q, w p * (K p q * (w q * F q)) = ∑ p, w p * h p * F p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hh q, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hKs p q]; ring
  have e3 : ∑ p, ∑ q, w p * (K p q * w q) = y := by
    rw [hy]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, ← hh p]
  have e4 : ∑ p, ∑ q, w p * (F p - c) * (K p q * (w q * (F q - c))) =
      ∑ p, ∑ q, w p * F p * (K p q * (w q * F q)) - c * ∑ p, ∑ q, w p * F p * (K p q * w q)
        - c * ∑ p, ∑ q, w p * (K p q * (w q * F q)) + c ^ 2 * ∑ p, ∑ q, w p * (K p q * w q) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have e5 : ∑ p, w p * h p * (F p - c) ^ 2 =
      ∑ p, w p * h p * F p ^ 2 - 2 * c * ∑ p, w p * h p * F p + c ^ 2 * ∑ p, w p * h p := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [e4, e5, e1, e2, e3, ← hy] at h1
  linarith

/-- one-variable inequality (L4): the integrand lies above its tangent at `h = y` -/
theorem poly_bound (M y h : ℝ) (hM : M ^ 2 ≤ 15 * y ^ 2 + 43 * y) (hy : 1 ≤ y) (hh : 0 ≤ h) :
    (9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5)
      + (54 * y ^ 5 - 4 * M ^ 2 * y ^ 3 + 920 * y ^ 4) * (h - y) ≤
    9 * h ^ 6 - M ^ 2 * h ^ 4 - 120 * y ^ 2 * h ^ 3 + 640 * y ^ 3 * h ^ 2 := by
  have hy0 : 0 < y := by linarith
  have key : 0 ≤ 9 * (h ^ 4 + 2 * h ^ 3 * y + 3 * h ^ 2 * y ^ 2 + 4 * h * y ^ 3 + 5 * y ^ 4)
      - M ^ 2 * (h ^ 2 + 2 * h * y + 3 * y ^ 2) - 120 * y ^ 2 * h + 400 * y ^ 3 := by
    obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ h = r * y := ⟨h / y, div_nonneg hh hy0.le, by field_simp⟩
    have hA : 0 ≤ 9 * r ^ 4 + 18 * r ^ 3 + 12 * r ^ 2 + 6 * r := by positivity
    have hq : 0 ≤ 9 * r ^ 4 + 18 * r ^ 3 - 31 * r ^ 2 - 200 * r + 271 := by
      nlinarith [sq_nonneg (3 * r ^ 2 + 3 * r - 121 / 10), sq_nonneg (r - 637 / 326)]
    have h1 : 0 ≤ y ^ 3 * ((y - 1) * (9 * r ^ 4 + 18 * r ^ 3 + 12 * r ^ 2 + 6 * r)
        + (9 * r ^ 4 + 18 * r ^ 3 - 31 * r ^ 2 - 200 * r + 271)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) hA) hq)
    have h2 := mul_le_mul_of_nonneg_right hM
      (show 0 ≤ (r * y) ^ 2 + 2 * (r * y) * y + 3 * y ^ 2 by positivity)
    nlinarith [h1, h2]
  have h2 := mul_nonneg (sq_nonneg (h - y)) key
  have h3 : (h - y) ^ 2 * (9 * (h ^ 4 + 2 * h ^ 3 * y + 3 * h ^ 2 * y ^ 2 + 4 * h * y ^ 3 + 5 * y ^ 4)
      - M ^ 2 * (h ^ 2 + 2 * h * y + 3 * y ^ 2) - 120 * y ^ 2 * h + 400 * y ^ 3) =
      (9 * h ^ 6 - M ^ 2 * h ^ 4 - 120 * y ^ 2 * h ^ 3 + 640 * y ^ 3 * h ^ 2) -
      ((9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5)
      + (54 * y ^ 5 - 4 * M ^ 2 * y ^ 3 + 920 * y ^ 4) * (h - y)) := by ring
  rw [h3] at h2
  linarith

/-- the expansion (L2): the terms `Tr T^4 D` cancel -/
theorem trace_expand (T D : Matrix I I ℝ) :
    trace ((T * T - (1 / 6 : ℝ) • (D * T)) * ((T * T - (1 / 6 : ℝ) • (T * D)) * ((3 : ℝ) • T + D))) =
      3 * trace (T * T * T * T * T) - (1 / 3) * trace (T * T * T * D * D)
        + (1 / 12) * trace (T * T * D * T * D) + (1 / 36) * trace (T * T * D * D * D) := by
  have e : (T * T - (1 / 6 : ℝ) • (D * T)) * ((T * T - (1 / 6 : ℝ) • (T * D)) * ((3 : ℝ) • T + D)) =
      (3 : ℝ) • (T * T * T * T * T) + T * T * T * T * D - (1 / 2 : ℝ) • (T * T * T * D * T)
        - (1 / 6 : ℝ) • (T * T * T * D * D) - (1 / 2 : ℝ) • (D * T * T * T * T)
        - (1 / 6 : ℝ) • (D * T * T * T * D) + (1 / 12 : ℝ) • (D * T * T * D * T)
        + (1 / 36 : ℝ) • (D * T * T * D * D) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_add, smul_smul, ← Matrix.mul_assoc]
    module
  have c1 : trace (T * T * T * D * T) = trace (T * T * T * T * D) := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have c2 : trace (D * T * T * T * T) = trace (T * T * T * T * D) := by
    rw [show D * T * T * T * T = D * (T * T * T * T) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have c3 : trace (D * T * T * T * D) = trace (T * T * T * D * D) := by
    rw [show D * T * T * T * D = D * (T * T * T * D) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have c4 : trace (D * T * T * D * T) = trace (T * T * D * T * D) := by
    rw [show D * T * T * D * T = D * (T * T * D * T) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have c5 : trace (D * T * T * D * D) = trace (T * T * D * D * D) := by
    rw [show D * T * T * D * D = D * (T * T * D * D) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  rw [e]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, c1, c2, c3, c4, c5]
  ring

/-- `B <= A` in (L2) -/
theorem trace_B_le_A (T : Matrix I I ℝ) (h : I → ℝ) (hT : ∀ p q, 0 ≤ T p q) :
    trace (T * T * diagonal h * T * diagonal h) ≤ trace (T * T * T * diagonal h * diagonal h) := by
  have hTT : ∀ p q, 0 ≤ (T * T) p q := fun p q => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun r _ => mul_nonneg (hT _ _) (hT _ _)
  have a1 : trace (T * T * T * diagonal h * diagonal h) =
      ∑ p, ∑ q, (T * T) p q * T q p * h p ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  have a2 : trace (T * T * T * diagonal h * diagonal h) =
      ∑ p, ∑ q, (T * T) p q * T q p * h q ^ 2 := by
    rw [show T * T * T * diagonal h * diagonal h = T * (T * T * diagonal h * diagonal h) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_diagonal]; ring
  have b1 : trace (T * T * diagonal h * T * diagonal h) =
      ∑ p, ∑ q, (T * T) p q * T q p * (h p * h q) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.mul_diagonal]; ring
  have s : 0 ≤ ∑ p, ∑ q, (T * T) p q * T q p * (h p - h q) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg (hTT p q) (hT q p)) (sq_nonneg _)
  have s2 : ∑ p, ∑ q, (T * T) p q * T q p * (h p - h q) ^ 2 =
      ∑ p, ∑ q, (T * T) p q * T q p * h p ^ 2 + ∑ p, ∑ q, (T * T) p q * T q p * h q ^ 2
        - 2 * ∑ p, ∑ q, (T * T) p q * T q p * (h p * h q) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [s2, ← a1, ← a2, ← b1] at s
  linarith

/-- the quadratic form of `3T + D` summed over the columns of `Y = KEK - DK/6`, as a trace -/
theorem sum_form_eq_trace (K : Matrix I I ℝ) (w h : I → ℝ) (hKs : ∀ p q, K p q = K q p) :
    let T := K * diagonal w
    let D := diagonal h
    let Y := K * diagonal w * K - (1 / 6 : ℝ) • (diagonal h * K)
    ∑ p, w p * (3 * ∑ q, ∑ r, w q * Y q p * (K q r * (w r * Y r p)) + ∑ q, w q * h q * Y q p ^ 2) =
      trace ((T * T - (1 / 6 : ℝ) • (D * T)) * ((T * T - (1 / 6 : ℝ) • (T * D)) * ((3 : ℝ) • T + D))) := by
  intro T D Y
  have hKt : Kᵀ = K := by ext p q; exact hKs q p
  have hYt : Yᵀ = K * diagonal w * K - (1 / 6 : ℝ) • (K * diagonal h) := by
    simp only [Y, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hKt,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hc : diagonal h * diagonal w = diagonal w * diagonal h := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; ring
  have m1 : Y * diagonal w = T * T - (1 / 6 : ℝ) • (D * T) := by
    simp only [Y, T, D, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have m2 : Yᵀ * ((3 : ℝ) • (diagonal w * K * diagonal w) + diagonal w * diagonal h) =
      (T * T - (1 / 6 : ℝ) • (T * D)) * ((3 : ℝ) • T + D) := by
    rw [hYt]
    have z : K * diagonal h * diagonal w = K * diagonal w * diagonal h := by
      rw [Matrix.mul_assoc, hc, Matrix.mul_assoc]
    simp only [T, D, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, z]
  have m3 : trace (diagonal w * (Yᵀ * ((3 : ℝ) • (diagonal w * K * diagonal w) + diagonal w * diagonal h)) * Y) =
      ∑ p, w p * (3 * ∑ q, ∑ r, w q * Y q p * (K q r * (w r * Y r p)) + ∑ q, w q * h q * Y q p ^ 2) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    · congr 1
      rw [Matrix.mul_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]; ring
    · rw [← Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [← m3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, m1, m2]

/-- Part L for an abstract kernel operator -/
theorem abstract_large_x (K : Matrix I I ℝ) (w h : I → ℝ) (M y : ℝ)
    (hK0 : ∀ p q, 0 ≤ K p q) (hKs : ∀ p q, K p q = K q p)
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hh : ∀ p, h p = ∑ q, K p q * w q) (hy : y = ∑ p, w p * h p)
    (hP : ∀ F : I → ℝ, 0 ≤ 3 * ∑ p, ∑ q, w p * F p * (K p q * (w q * F q))
      + ∑ p, w p * h p * F p ^ 2)
    (hC : ∀ p, ∑ q, K p q ^ 2 * w q ≤ M ^ 2 * h p)
    (hA : ∀ p, h p ^ 4 ≤ ∑ q, ∑ r, K p q * w q * (K q r * w r) * K r p)
    (hM : M ^ 2 ≤ 15 * y ^ 2 + 43 * y) (hy1 : 1 ≤ y) :
    9 * y ^ 6 + 100 * y ^ 5 - M ^ 2 * y ^ 4 ≤ 108 * trace ((K * diagonal w) ^ 5) := by
  set T := K * diagonal w with hT
  have hT0 : ∀ p q, 0 ≤ T p q := fun p q => by
    rw [hT, Matrix.mul_diagonal]; exact mul_nonneg (hK0 _ _) (hw _)
  have hh0 : ∀ p, 0 ≤ h p := fun p => by
    rw [hh p]; exact Finset.sum_nonneg fun q _ => mul_nonneg (hK0 _ _) (hw _)
  -- moments
  set m2 := ∑ p, w p * h p ^ 2 with hm2
  set m3 := ∑ p, w p * h p ^ 3 with hm3
  set m4 := ∑ p, w p * h p ^ 4 with hm4
  set m6 := ∑ p, w p * h p ^ 6 with hm6
  set H := ∑ p, ∑ q, w p * h p * (K p q * (w q * h q)) with hH
  -- <h,Th> from below
  have s1 : 8 * y * m2 - 4 * y ^ 3 ≤ 3 * H + m3 := by
    have := lin_bound K w h y hKs hh hy hP h y
    have a : ∑ p, w p * h p * h p = m2 := Finset.sum_congr rfl fun p _ => by ring
    have b : ∑ p, w p * h p * h p ^ 2 = m3 := Finset.sum_congr rfl fun p _ => by ring
    rw [a, b] at this
    nlinarith [this]
  -- Tr X* S X from below
  have s2 : 8 * (5 / 6 * y ^ 2) * (H - m3 / 6) - 4 * (5 / 6 * y ^ 2) ^ 2 * y ≤
      3 * trace (T * T * T * T * T) - (1 / 3) * trace (T * T * T * diagonal h * diagonal h)
        + (1 / 12) * trace (T * T * diagonal h * T * diagonal h)
        + (1 / 36) * trace (T * T * diagonal h * diagonal h * diagonal h) := by
    rw [← trace_expand, ← sum_form_eq_trace K w h hKs]
    set Y := K * diagonal w * K - (1 / 6 : ℝ) • (diagonal h * K) with hY
    have a : ∀ p, w p * (8 * (5 / 6 * y ^ 2) * (∑ q, w q * h q * Y q p) - 4 * (5 / 6 * y ^ 2) ^ 2 * y) ≤
        w p * (3 * ∑ q, ∑ r, w q * Y q p * (K q r * (w r * Y r p)) + ∑ q, w q * h q * Y q p ^ 2) :=
      fun p => mul_le_mul_of_nonneg_left
        (lin_bound K w h y hKs hh hy hP (fun q => Y q p) (5 / 6 * y ^ 2)) (hw p)
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun p _ => a p)
    have b : ∑ p, w p * ∑ q, w q * h q * Y q p = H - m3 / 6 := by
      have b1 : ∀ q, ∑ p, Y q p * w p = ∑ r, K q r * (w r * h r) - h q ^ 2 / 6 := by
        intro q
        have b2 : ∀ p, Y q p * w p = (∑ r, K q r * w r * (K r p * w p)) - (1 / 6) * h q * (K q p * w p) := by
          intro p
          rw [hY, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_apply, smul_eq_mul,
            sub_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_diagonal]; ring
          · ring
        simp only [b2]
        rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum, ← hh q]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, ← hh r]; ring
        · ring
      have b3 : ∑ p, w p * ∑ q, w q * h q * Y q p = ∑ q, w q * h q * ∑ p, Y q p * w p := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      rw [b3]
      simp only [b1, mul_sub, Finset.sum_sub_distrib]
      rw [hH, hm3, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
      · exact Finset.sum_congr rfl fun q _ => by ring
    have c : ∀ p, w p * (8 * (5 / 6 * y ^ 2) * (∑ q, w q * h q * Y q p) - 4 * (5 / 6 * y ^ 2) ^ 2 * y) =
        8 * (5 / 6 * y ^ 2) * (w p * ∑ q, w q * h q * Y q p) - 4 * (5 / 6 * y ^ 2) ^ 2 * y * w p :=
      fun p => by ring
    simp only [c]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, b, hw1, mul_one]
  -- the three error traces
  have sB := trace_B_le_A T h hT0
  have sA : m6 ≤ trace (T * T * T * diagonal h * diagonal h) := by
    rw [hm6]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine Finset.sum_le_sum fun p _ => ?_
    have a : (T * T * T) p p = w p * ∑ q, ∑ r, K p q * w q * (K q r * w r) * K r p := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hT, Matrix.mul_diagonal]; ring
    rw [a]
    have b := mul_le_mul_of_nonneg_left (hA p) (mul_nonneg (hw p) (sq_nonneg (h p)))
    calc w p * h p ^ 6 = w p * h p ^ 2 * h p ^ 4 := by ring
      _ ≤ _ := b
      _ = _ := by ring
  have sC : trace (T * T * diagonal h * diagonal h * diagonal h) ≤ M ^ 2 * m4 := by
    rw [hm4, Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    refine Finset.sum_le_sum fun p _ => ?_
    have a : (T * T) p p = w p * ∑ q, K p q ^ 2 * w q := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [hT, Matrix.mul_diagonal]; rw [hKs q p]; ring
    rw [a]
    have b := mul_le_mul_of_nonneg_left (hC p) (mul_nonneg (hw p) (pow_nonneg (hh0 p) 3))
    calc w p * (∑ q, K p q ^ 2 * w q) * h p * h p * h p
        = w p * h p ^ 3 * ∑ q, K p q ^ 2 * w q := by ring
      _ ≤ _ := b
      _ = _ := by ring
  -- the one-variable inequality, integrated
  have sP : 9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5 ≤
      9 * m6 - M ^ 2 * m4 - 120 * y ^ 2 * m3 + 640 * y ^ 3 * m2 := by
    have a : ∀ p, w p * ((9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5)
        + (54 * y ^ 5 - 4 * M ^ 2 * y ^ 3 + 920 * y ^ 4) * (h p - y)) ≤
        w p * (9 * h p ^ 6 - M ^ 2 * h p ^ 4 - 120 * y ^ 2 * h p ^ 3 + 640 * y ^ 3 * h p ^ 2) :=
      fun p => mul_le_mul_of_nonneg_left (poly_bound M y (h p) hM hy1 (hh0 p)) (hw p)
    have b := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => a p
    have c1 : ∑ p, w p * ((9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5)
        + (54 * y ^ 5 - 4 * M ^ 2 * y ^ 3 + 920 * y ^ 4) * (h p - y)) =
        (9 * y ^ 6 - M ^ 2 * y ^ 4 + 520 * y ^ 5) * ∑ p, w p
        + (54 * y ^ 5 - 4 * M ^ 2 * y ^ 3 + 920 * y ^ 4) * (∑ p, w p * h p - y * ∑ p, w p) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have c2 : ∑ p, w p * (9 * h p ^ 6 - M ^ 2 * h p ^ 4 - 120 * y ^ 2 * h p ^ 3 + 640 * y ^ 3 * h p ^ 2) =
        9 * m6 - M ^ 2 * m4 - 120 * y ^ 2 * m3 + 640 * y ^ 3 * m2 := by
      rw [hm6, hm4, hm3, hm2]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [c1, c2, hw1, ← hy] at b
    linarith
  have e5 : T ^ 5 = T * T * T * T * T := by simp only [pow_succ, pow_zero, one_mul]
  rw [e5]
  have s3 : 80 * y ^ 2 * (8 * y * m2 - 4 * y ^ 3) ≤ 80 * y ^ 2 * (3 * H + m3) :=
    mul_le_mul_of_nonneg_left s1 (by positivity)
  nlinarith [s2, s3, sA, sB, sC, sP]

end Abstract


section Kernel

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- weighted Cauchy-Schwarz -/
theorem wcs {ι : Type*} [Fintype ι] (b g : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, b i * g i) ^ 2 ≤ (∑ i, b i) * ∑ i, b i * g i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ => hb i)
    (fun i _ => mul_nonneg (hb i) (sq_nonneg _)) (fun i _ => le_of_eq (by ring))

/-- the weighted four-cycle bound: two Cauchy-Schwarz steps -/
theorem c4_cs (W : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v) :
    (∑ u, ∑ v, a u * b v * W u v) ^ 4 ≤ (∑ u, a u) ^ 2 * (∑ v, b v) ^ 2 *
      ∑ u, ∑ u', ∑ v, ∑ v', a u * a u' * (b v * b v') * (W u v * W u v' * (W u' v * W u' v')) := by
  set P : X → X → ℝ := fun u u' => ∑ v, b v * (W u v * W u' v) with hP
  set R := ∑ u, ∑ u', a u * a u' * P u u' with hR
  have s1 : (∑ u, ∑ v, a u * b v * W u v) ^ 2 ≤ (∑ v, b v) * R := by
    have e1 : ∑ u, ∑ v, a u * b v * W u v = ∑ v, b v * ∑ u, a u * W u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have e2 : ∑ v, b v * (∑ u, a u * W u v) ^ 2 = R := by
      have e3 : ∀ v, b v * (∑ u, a u * W u v) ^ 2 = ∑ u, ∑ u', a u * a u' * (b v * (W u v * W u' v)) := by
        intro v
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u' _ => by ring
      simp only [e3]
      rw [Finset.sum_comm, hR]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [hP, Finset.mul_sum]
    rw [e1, ← e2]
    exact wcs b _ hb
  have s2 : R ^ 2 ≤ (∑ u, a u) ^ 2 * ∑ u, ∑ u', a u * a u' * P u u' ^ 2 := by
    have := wcs (fun p : X × X => a p.1 * a p.2) (fun p => P p.1 p.2)
      (fun p => mul_nonneg (ha _) (ha _))
    simp only [Fintype.sum_prod_type] at this
    rwa [← Finset.sum_mul_sum, ← sq] at this
  have e4 : ∑ u, ∑ u', a u * a u' * P u u' ^ 2 =
      ∑ u, ∑ u', ∑ v, ∑ v', a u * a u' * (b v * b v') * (W u v * W u v' * (W u' v * W u' v')) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [hP]
    simp only
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v' _ => by ring
  rw [← e4]
  calc (∑ u, ∑ v, a u * b v * W u v) ^ 4 = ((∑ u, ∑ v, a u * b v * W u v) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ v, b v) * R) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) s1 2
    _ = (∑ v, b v) ^ 2 * R ^ 2 := by ring
    _ ≤ (∑ v, b v) ^ 2 * ((∑ u, a u) ^ 2 * ∑ u, ∑ u', a u * a u' * P u u' ^ 2) :=
        mul_le_mul_of_nonneg_left s2 (sq_nonneg _)
    _ = _ := by ring

/-- the four-cycle weight -/
def Q4 (W : X → Y → ℝ) (u u' : X) (v v' : Y) : ℝ := W u v * W u v' * (W u' v * W u' v')

theorem swapU (φ : X → X → Y → Y → ℝ) :
    ∑ u, ∑ u', ∑ v, ∑ v', φ u u' v v' = ∑ u, ∑ u', ∑ v, ∑ v', φ u' u v v' := Finset.sum_comm

theorem swapV (φ : X → X → Y → Y → ℝ) :
    ∑ u, ∑ u', ∑ v, ∑ v', φ u u' v v' = ∑ u, ∑ u', ∑ v, ∑ v', φ u u' v' v :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem reorder (φ : X → X → Y → Y → ℝ) :
    ∑ v, ∑ v', ∑ u, ∑ u', φ u u' v v' = ∑ u, ∑ u', ∑ v, ∑ v', φ u u' v v' := by
  calc ∑ v, ∑ v', ∑ u, ∑ u', φ u u' v v' = ∑ v, ∑ u, ∑ v', ∑ u', φ u u' v v' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ v', ∑ u', φ u u' v v' := Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ u', ∑ v', φ u u' v v' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ u, ∑ u', ∑ v, ∑ v', φ u u' v v' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- (L1): three sums of squares give `3T + D >= 0` -/
theorem three_squares (W : X → Y → ℝ) (h0 : ∀ u v, 0 ≤ W u v) (F : X → Y → ℝ) :
    0 ≤ 3 * ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v * F u' v')
      + ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * F u v ^ 2 := by
  set SD := ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * F u v ^ 2 with hSD
  set ST := ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v * F u' v') with hST
  set S1 := ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v * F u v') with hS1
  set S2 := ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v * F u' v) with hS2
  -- first square
  have q1 : 0 ≤ SD - S1 - S2 + ST := by
    set E1 := ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v * (F u v - F u' v - F u v' + F u' v'))
      with hE1
    have a1 : E1 = SD - S1 - S2 + ST := by
      rw [hE1, hSD, hS1, hS2, hST]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring
    have a2 : ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u' v * (F u v - F u' v - F u v' + F u' v')) = -E1 := by
      rw [swapU, hE1]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have a3 : ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v' * (F u v - F u' v - F u v' + F u' v')) = -E1 := by
      rw [swapV, hE1]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have a4 : ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u' v' * (F u v - F u' v - F u v' + F u' v')) = E1 := by
      rw [swapU, swapV, hE1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have a5 : ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v - F u' v - F u v' + F u' v') ^ 2 = 4 * E1 := by
      have : ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v - F u' v - F u v' + F u' v') ^ 2 =
          E1 - ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u' v * (F u v - F u' v - F u v' + F u' v'))
            - ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v' * (F u v - F u' v - F u v' + F u' v'))
            + ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u' v' * (F u v - F u' v - F u v' + F u' v')) := by
        rw [hE1]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by ring
      rw [this, a2, a3, a4]; ring
    have a6 : 0 ≤ ∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F u v - F u' v - F u v' + F u' v') ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ =>
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun v' _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (mul_nonneg (h0 _ _) (h0 _ _))) (sq_nonneg _)
    rw [a5, a1] at a6
    linarith
  -- second square
  have q2 : 0 ≤ S1 + ST := by
    set P : X → X → ℝ := fun u u' => ∑ v, W u v * W u' v * F u v with hP
    have b1 : ∑ u, ∑ u', P u u' * P u u' = S1 := by
      rw [hS1]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [hP]; simp only; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have b2 : ∑ u, ∑ u', P u u' * P u' u = ST := by
      rw [hST]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [hP]; simp only; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have b3 : ∑ u, ∑ u', P u' u * P u' u = S1 := by rw [Finset.sum_comm, b1]
    have b4 : ∑ u, ∑ u', (P u u' + P u' u) ^ 2 = 2 * (S1 + ST) := by
      have : ∑ u, ∑ u', (P u u' + P u' u) ^ 2 =
          ∑ u, ∑ u', P u u' * P u u' + 2 * ∑ u, ∑ u', P u u' * P u' u + ∑ u, ∑ u', P u' u * P u' u := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
      rw [this, b1, b2, b3]; ring
    have b5 : 0 ≤ ∑ u, ∑ u', (P u u' + P u' u) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => sq_nonneg _
    rw [b4] at b5; linarith
  -- third square
  have q3 : 0 ≤ S2 + ST := by
    set P : Y → Y → ℝ := fun v v' => ∑ u, W u v * W u v' * F u v with hP
    have b1 : ∑ v, ∑ v', P v v' * P v v' = S2 := by
      rw [hS2, ← reorder]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [hP]; simp only; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have b2 : ∑ v, ∑ v', P v v' * P v' v = ST := by
      rw [hST, ← reorder]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      rw [hP]; simp only; rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have b3 : ∑ v, ∑ v', P v' v * P v' v = S2 := by rw [Finset.sum_comm, b1]
    have b4 : ∑ v, ∑ v', (P v v' + P v' v) ^ 2 = 2 * (S2 + ST) := by
      have : ∑ v, ∑ v', (P v v' + P v' v) ^ 2 =
          ∑ v, ∑ v', P v v' * P v v' + 2 * ∑ v, ∑ v', P v v' * P v' v + ∑ v, ∑ v', P v' v * P v' v := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
      rw [this, b1, b2, b3]; ring
    have b5 : 0 ≤ ∑ v, ∑ v', (P v v' + P v' v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => sq_nonneg _
    rw [b4] at b5; linarith
  linarith

end Kernel

section Bridge

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- normalised count of the 15-edge graph `K_{5,5} - C_10` for a kernel `W` -/
noncomputable def kt5 (W : X → Y → ℝ) : ℝ :=
  (∑ x : Fin 5 → X, ∑ y : Fin 5 → Y,
    ∏ i : Fin 5, (W (x i) (y i) * W (x i) (y (i + 1)) * W (x i) (y (i + 2)))) /
      ((Fintype.card X : ℝ) * Fintype.card Y) ^ 5

/-- normalised four-cycle count of a kernel `W` -/
noncomputable def kc4 (W : X → Y → ℝ) : ℝ :=
  (∑ u : X, ∑ v : Y, ∑ u' : X, ∑ v' : Y, W u v * W u v' * W u' v * W u' v') /
    ((Fintype.card X : ℝ) * Fintype.card Y) ^ 2

/-- coordinates of a function on `Fin 5`, in the order in which `trace` lists them -/
def fin5Equiv (I : Type*) : (Fin 5 → I) ≃ I × I × I × I × I where
  toFun p := (p 0, p 4, p 3, p 2, p 1)
  invFun t := ![t.1, t.2.2.2.2, t.2.2.2.1, t.2.2.1, t.2.1]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv t := rfl

/-- `Tr T^5` is the sum over closed walks of length five -/
theorem trace_pow_five {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) :
    trace (T ^ 5) = ∑ p : Fin 5 → I, ∏ i : Fin 5, T (p i) (p (i + 1)) := by
  have e5 : T ^ 5 = T * T * T * T * T := by simp only [pow_succ, pow_zero, one_mul]
  rw [e5, ← Equiv.sum_comp (fin5Equiv I).symm]
  simp only [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p4 _ =>
    Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p1 _ => ?_
  rw [Fin.prod_univ_five]
  rfl

/-- `Tr T^5` for the rung operator `T` of `W` counts the 15-edge graph -/
theorem trace_eq_kt5 [DecidableEq X] [DecidableEq Y] (W : X → Y → ℝ) (n : ℝ) :
    trace (((Matrix.of fun p q : X × Y => W p.1 q.2 * W q.1 p.2) *
        diagonal (fun p : X × Y => W p.1 p.2 / n)) ^ 5) =
      (∑ x : Fin 5 → X, ∑ y : Fin 5 → Y,
        ∏ i : Fin 5, (W (x i) (y i) * W (x i) (y (i + 1)) * W (x i) (y (i + 2)))) / n ^ 5 := by
  rw [trace_pow_five, ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin 5) (fun _ => X) (fun _ => Y)).symm,
    Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.addRight (1 : Fin 5)) (Equiv.refl Y)).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.of_apply, Fin.prod_univ_five, show (0 : Fin 5) + 1 = 1 from rfl,
    show (1 : Fin 5) + 1 = 2 from rfl, show (2 : Fin 5) + 1 = 3 from rfl, show (3 : Fin 5) + 1 = 4 from rfl,
    show (4 : Fin 5) + 1 = 0 from rfl, show (0 : Fin 5) + 2 = 2 from rfl,
    show (1 : Fin 5) + 2 = 3 from rfl, show (2 : Fin 5) + 2 = 4 from rfl, show (3 : Fin 5) + 2 = 0 from rfl,
    show (4 : Fin 5) + 2 = 1 from rfl, Equiv.arrowProdEquivProdArrow, Equiv.arrowCongr, Equiv.coe_fn_symm_mk,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp, id, Equiv.coe_addRight]
  ring

/-- the four-cycle density of a kernel with row means 1 is at least 1 -/
theorem one_le_kc4 [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (hrow : ∀ u, ∑ v, W u v = Fintype.card Y) : 1 ≤ kc4 W := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card X : ℝ) * Fintype.card Y with hn
  have hn0 : 0 < n := mul_pos hX hY
  have c := c4_cs W (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
  simp only [one_mul, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at c
  have e : ∑ u : X, ∑ v : Y, ∑ u' : X, ∑ v' : Y, W u v * W u v' * W u' v * W u' v' =
      ∑ u, ∑ u', ∑ v, ∑ v', W u v * W u v' * (W u' v * W u' v') := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun v' _ => by ring
  rw [kc4, e, ← hn, le_div_iff₀ (by positivity), one_mul]
  rw [← hn] at c
  have c2 : n ^ 2 * n ^ 2 ≤ n ^ 2 * ∑ u, ∑ u', ∑ v, ∑ v', W u v * W u v' * (W u' v * W u' v') := by
    calc n ^ 2 * n ^ 2 = n ^ 4 := by ring
      _ ≤ _ := c
      _ = _ := by rw [hn]; ring
  exact le_of_mul_le_mul_left c2 (by positivity)

/-- **Part L for kernels, any `M`.** `W : X × Y → [0, M]` with all row and column means 1, `y = kc4 W`, `M² ≤ 15y² + 43y`. -/
theorem kernel_large_x_gen [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) (M : ℝ)
    (h0 : ∀ u v, 0 ≤ W u v) (hWM : ∀ u v, W u v ≤ M)
    (hrow : ∀ u, ∑ v, W u v = Fintype.card Y) (hcol : ∀ v, ∑ u, W u v = Fintype.card X)
    (hM : M ^ 2 ≤ 15 * kc4 W ^ 2 + 43 * kc4 W) :
    (9 * kc4 W ^ 6 + 100 * kc4 W ^ 5 - M ^ 2 * kc4 W ^ 4) / 108 ≤ kt5 W := by
  classical
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card X : ℝ) * Fintype.card Y with hn
  have hn0 : 0 < n := mul_pos hX hY
  set K : Matrix (X × Y) (X × Y) ℝ := Matrix.of fun p q : X × Y => W p.1 q.2 * W q.1 p.2 with hK
  set w : X × Y → ℝ := fun p => W p.1 p.2 / n with hw
  set h : X × Y → ℝ := fun p => ∑ q, K p q * w q with hh
  have Kval : ∀ u v u' v', K (u, v) (u', v') = W u v' * W u' v := fun _ _ _ _ => rfl
  have wval : ∀ u v, w (u, v) = W u v / n := fun _ _ => rfl
  have hval : ∀ u v, h (u, v) = (∑ u', ∑ v', W u' v * W u v' * W u' v') / n := by
    intro u v
    simp only [hh, Fintype.sum_prod_type, Kval, wval, Finset.sum_div]
    exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => by ring
  have hK0 : ∀ p q, 0 ≤ K p q := fun p q => mul_nonneg (h0 _ _) (h0 _ _)
  have hKM : ∀ p q, K p q ≤ M ^ 2 := fun p q => by
    rw [sq]; exact mul_le_mul (hWM _ _) (hWM _ _) (h0 _ _) ((h0 p.1 p.2).trans (hWM _ _))
  have hKs : ∀ p q, K p q = K q p := fun p q => mul_comm _ _
  have hw0 : ∀ p, 0 ≤ w p := fun p => div_nonneg (h0 _ _) hn0.le
  have hw1 : ∑ p, w p = 1 := by
    simp only [Fintype.sum_prod_type, wval, ← Finset.sum_div, hrow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact div_self hn0.ne'
  have hy : kc4 W = ∑ p, w p * h p := by
    simp only [kc4, hh, Finset.mul_sum, Fintype.sum_prod_type, Kval, wval, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [← hn]; ring
  have hy1 : 1 ≤ kc4 W := one_le_kc4 W hrow
  have hP : ∀ F : X × Y → ℝ, 0 ≤ 3 * ∑ p, ∑ q, w p * F p * (K p q * (w q * F q))
      + ∑ p, w p * h p * F p ^ 2 := by
    intro F
    have t := three_squares W h0 (fun u v => F (u, v))
    have e1 : ∑ p, ∑ q, w p * F p * (K p q * (w q * F q)) =
        (∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * (F (u, v) * F (u', v'))) / n ^ 2 := by
      simp only [Fintype.sum_prod_type, Kval, wval, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    have e2 : ∑ p, w p * h p * F p ^ 2 =
        (∑ u, ∑ u', ∑ v, ∑ v', Q4 W u u' v v' * F (u, v) ^ 2) / n ^ 2 := by
      simp only [hh, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type, Kval, wval, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun v' _ => by simp only [Q4]; ring
    rw [e1, e2, ← mul_div_assoc, ← add_div]
    exact div_nonneg t (by positivity)
  have hC : ∀ p, ∑ q, K p q ^ 2 * w q ≤ M ^ 2 * h p := by
    intro p
    simp only [hh]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have := mul_le_mul_of_nonneg_right (hKM p q) (mul_nonneg (hK0 p q) (hw0 q))
    calc K p q ^ 2 * w q = K p q * (K p q * w q) := by ring
      _ ≤ _ := this
  have hA : ∀ p, h p ^ 4 ≤ ∑ q, ∑ r, K p q * w q * (K q r * w r) * K r p := by
    rintro ⟨u, v⟩
    have c := c4_cs W (fun u' => W u' v) (fun v' => W u v') (fun _ => h0 _ _) (fun _ => h0 _ _)
    simp only [hrow, hcol] at c
    have e : ∑ q, ∑ r, K (u, v) q * w q * (K q r * w r) * K r (u, v) =
        (∑ a, ∑ a', ∑ b, ∑ b', W a v * W a' v * (W u b * W u b') *
          (W a b * W a b' * (W a' b * W a' b'))) / n ^ 2 := by
      simp only [Fintype.sum_prod_type, Kval, wval, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun b' _ => by ring
    rw [e, hval, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ u', ∑ v', W u' v * W u v' * W u' v') ^ 4 * n ^ 2
        ≤ ((Fintype.card X : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ 2 *
          ∑ a, ∑ a', ∑ b, ∑ b', W a v * W a' v * (W u b * W u b') *
          (W a b * W a b' * (W a' b * W a' b'))) * n ^ 2 :=
          mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by rw [hn]; ring
  have key := abstract_large_x K w h M (kc4 W) hK0 hKs hw0 hw1 (fun _ => rfl) hy hP hC hA hM hy1
  rw [hK, hw, trace_eq_kt5 W n] at key
  rw [kt5, ← hn]
  linarith

/-- **Part L for kernels, `M ≤ 28/5`.** `W : X × Y → [0, M]` with all row and column means 1. -/
theorem kernel_large_x [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) (M : ℝ)
    (h0 : ∀ u v, 0 ≤ W u v) (hWM : ∀ u v, W u v ≤ M)
    (hrow : ∀ u, ∑ v, W u v = Fintype.card Y) (hcol : ∀ v, ∑ u, W u v = Fintype.card X)
    (hM : M ^ 2 ≤ 784 / 25) :
    (9 * kc4 W ^ 6 + 100 * kc4 W ^ 5 - M ^ 2 * kc4 W ^ 4) / 108 ≤ kt5 W :=
  kernel_large_x_gen W M h0 hWM hrow hcol (by nlinarith [one_le_kc4 W hrow])

end Bridge

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- normalised weighted count of the 15 constraints of Green 12 (K_{5,5} minus C_10) -/
noncomputable def t5 (f : G → ℝ) : ℝ :=
  (∑ x : Fin 5 → G, ∑ y : Fin 5 → G,
    ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) /
      (Fintype.card G : ℝ) ^ 10

/-- normalised weighted count of four-cycles; equals 1 + sum over nontrivial characters of |f^|^4 -/
noncomputable def c4 (f : G → ℝ) : ℝ :=
  (∑ u : G, ∑ v : G, ∑ u' : G, ∑ v' : G,
    f (u + v) * f (u + v') * f (u' + v) * f (u' + v')) / (Fintype.card G : ℝ) ^ 4

theorem t5_eq_kt5 (f : G → ℝ) : t5 f = kt5 (fun u v : G => f (u + v)) := by
  rw [t5, kt5, show ((Fintype.card G : ℝ) * Fintype.card G) ^ 5 = (Fintype.card G : ℝ) ^ 10 by ring]

theorem c4_eq_kc4 (f : G → ℝ) : c4 f = kc4 (fun u v : G => f (u + v)) := by
  rw [c4, kc4, show ((Fintype.card G : ℝ) * Fintype.card G) ^ 2 = (Fintype.card G : ℝ) ^ 4 by ring]

theorem row_mean (f : G → ℝ) (hmean : ∑ g, f g = Fintype.card G) (u : G) :
    ∑ v, f (u + v) = Fintype.card G := by
  rw [← hmean]; exact Equiv.sum_comp (Equiv.addLeft u) f

theorem col_mean (f : G → ℝ) (hmean : ∑ g, f g = Fintype.card G) (v : G) :
    ∑ u, f (u + v) = Fintype.card G := by
  rw [← hmean]; exact Equiv.sum_comp (Equiv.addRight v) f

theorem one_le_c4 (f : G → ℝ) (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ c4 f := by
  rw [c4_eq_kc4]; exact one_le_kc4 _ (row_mean f hmean)

/-- Part L for functions on a group, any bound `M` with `M² ≤ 15y² + 43y`, `y = c4 f`. -/
theorem large_x_gen (f : G → ℝ) (M : ℝ) (h0 : ∀ g, 0 ≤ f g) (hfM : ∀ g, f g ≤ M)
    (hmean : ∑ g, f g = Fintype.card G) (hM : M ^ 2 ≤ 15 * c4 f ^ 2 + 43 * c4 f) :
    (9 * c4 f ^ 6 + 100 * c4 f ^ 5 - M ^ 2 * c4 f ^ 4) / 108 ≤ t5 f := by
  rw [c4_eq_kc4] at hM
  rw [t5_eq_kt5, c4_eq_kc4]
  exact kernel_large_x_gen (fun u v : G => f (u + v)) M (fun _ _ => h0 _) (fun _ _ => hfM _)
    (row_mean f hmean) (col_mean f hmean) hM

/-- Part L: matrix algebra only, no characters. -/
theorem large_x (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h5 : ∀ g, f g ≤ 5)
    (hmean : ∑ g, f g = Fintype.card G) :
    (9 * c4 f ^ 6 + 100 * c4 f ^ 5 - 25 * c4 f ^ 4) / 108 ≤ t5 f := by
  have h := large_x_gen f 5 h0 h5 hmean (by nlinarith [one_le_c4 f hmean])
  rwa [show (5 : ℝ) ^ 2 = 25 by norm_num] at h

/-! ### Unconditional consequences of Part L -/

/-- `K_{5,5} - C_10` satisfies Sidorenko's inequality for every biregular kernel `W ≤ (28/5) * mean`
whose four-cycle density is at least `1.062 * mean ^ 4`. -/
theorem kernel_ge_one {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : X → Y → ℝ) (M : ℝ) (h0 : ∀ u v, 0 ≤ W u v) (hWM : ∀ u v, W u v ≤ M)
    (hrow : ∀ u, ∑ v, W u v = Fintype.card Y) (hcol : ∀ v, ∑ u, W u v = Fintype.card X)
    (hM : M ^ 2 ≤ 784 / 25) (hy : 1.062 ≤ kc4 W) : 1 ≤ kt5 W := by
  refine le_trans ?_ (kernel_large_x W M h0 hWM hrow hcol hM)
  set y := kc4 W
  have h4 : (1.062 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
  have hq : (84.99 : ℝ) ≤ 9 * y ^ 2 + 100 * y - M ^ 2 := by nlinarith
  have h5 : (1.062 : ℝ) ^ 4 * 84.99 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - M ^ 2) :=
    mul_le_mul h4 hq (by norm_num) (by positivity)
  have h108 : (108 : ℝ) ≤ (1.062 : ℝ) ^ 4 * 84.99 := by norm_num
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- the number of `(u, v, u', v')` with all four sums in `A` is `|G|` times the additive energy of `A` -/
theorem sum_four_eq_energy (A : Finset G) :
    (∑ u : G, ∑ v : G, ∑ u' : G, ∑ v' : G,
      (if u + v ∈ A ∧ u + v' ∈ A ∧ u' + v ∈ A ∧ u' + v' ∈ A then (1 : ℝ) else 0)) =
      Fintype.card G * (Finset.addEnergy A A : ℝ) := by
  -- the energy as a count over triples `(a, c, b)`
  have h1 : (Finset.addEnergy A A : ℝ) = ∑ a : G, ∑ c : G, ∑ b : G,
      (if a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ c - a + b ∈ A then (1 : ℝ) else 0) := by
    have h2 : Finset.addEnergy A A = (Finset.univ.filter fun t : G × G × G =>
        t.1 ∈ A ∧ t.2.2 ∈ A ∧ t.2.1 ∈ A ∧ t.2.1 - t.1 + t.2.2 ∈ A).card := by
      rw [Finset.addEnergy_eq_card_filter]
      refine Finset.card_nbij' (fun x => (x.1.1, x.2.2, x.2.1))
        (fun t => ((t.1, t.2.1 - t.1 + t.2.2), (t.2.2, t.2.1))) ?_ ?_ ?_ ?_
      · rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩ hx
        simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨⟨⟨ha, hd⟩, hb, hc⟩, e⟩ := hx
        have : c - a + b = d := by
          have : d = b + c - a := by rw [← e]; abel
          rw [this]; abel
        rw [this]; exact ⟨ha, hb, hc, hd⟩
      · rintro ⟨a, c, b⟩ hx
        simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨ha, hb, hc, hd⟩ := hx
        exact ⟨⟨⟨ha, hd⟩, hb, hc⟩, by abel⟩
      · rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩ hx
        simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx
        have : c - a + b = d := by
          have : d = b + c - a := by rw [← hx.2]; abel
          rw [this]; abel
        simp only [this]
      · rintro ⟨a, c, b⟩ _
        rfl
    rw [h2, Finset.card_filter]
    push_cast
    simp only [Fintype.sum_prod_type]
  rw [h1, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v => ?_
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun u' => ?_
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v' => ?_
  have e : u' + v - (u + v) + (u + v') = u' + v' := by abel
  simp only [Equiv.coe_addLeft, Equiv.coe_addRight, e]

/-- **Green 12 for sets of large additive energy, any density.** With `M = |G|/|A|` and
`y = |G| E(A) / |A|^4` the two conditions are `M² ≤ 15y² + 43y` and `108 ≤ 9y⁶ + 100y⁵ - M²y⁴`. -/
theorem green_12_of_energy_gen (A : Finset G) (hA : A.Nonempty) (M y : ℝ)
    (hMd : M * A.card = Fintype.card G)
    (hyd : y * (A.card : ℝ) ^ 4 = Fintype.card G * (Finset.addEnergy A A : ℝ))
    (h1 : M ^ 2 ≤ 15 * y ^ 2 + 43 * y) (h2 : 108 ≤ 9 * y ^ 6 + 100 * y ^ 5 - M ^ 2 * y ^ 4) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  intro N α valid
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hα : 0 < α := div_pos hAc hN
  have hαM : α⁻¹ = M := by
    simp only [α, N, inv_div]; rw [← hMd]; field_simp
  let f : G → ℝ := fun g => if g ∈ A then α⁻¹ else 0
  have h0 : ∀ g, 0 ≤ f g := by
    intro g; dsimp only [f]; split_ifs
    · exact (inv_pos.mpr hα).le
    · exact le_rfl
  have h5 : ∀ g, f g ≤ M := by
    intro g; dsimp only [f]; split_ifs
    · exact hαM.le
    · rw [← hαM]; exact (inv_pos.mpr hα).le
  have hmean : ∑ g, f g = Fintype.card G := by
    simp only [f, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [α, N]; field_simp
  have hc : c4 f = y := by
    have e : (∑ u : G, ∑ v : G, ∑ u' : G, ∑ v' : G, f (u + v) * f (u + v') * f (u' + v) * f (u' + v')) =
        α⁻¹ ^ 4 * (Fintype.card G * (Finset.addEnergy A A : ℝ)) := by
      rw [← sum_four_eq_energy]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
      simp only [f]
      by_cases a : u + v ∈ A <;> by_cases b : u + v' ∈ A <;> by_cases c : u' + v ∈ A <;>
        by_cases d : u' + v' ∈ A <;> simp [a, b, c, d]
      ring
    rw [c4, e, ← hyd, div_eq_iff (by positivity)]
    simp only [α, N]; field_simp
  have key : 1 ≤ t5 f := by
    refine le_trans ?_ (large_x_gen f M h0 h5 hmean (by rw [hc]; exact h1))
    rw [hc, le_div_iff₀ (by norm_num), one_mul]; exact h2
  have hprod : ∀ x y : Fin 5 → G,
      (∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        if (∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), x i + y j ∈ A)
          then (α⁻¹) ^ 15 else 0 := by
    intro x y
    split_ifs with h
    · have : ∀ i : Fin 5, f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)) = α⁻¹ ^ 3 := by
        intro i
        have h1 := h i i (by simp); have h2 := h i (i + 1) (by simp); have h3 := h i (i + 2) (by simp)
        simp only [f, if_pos h1, if_pos h2, if_pos h3]; ring
      rw [Finset.prod_congr rfl (fun i _ => this i)]; simp [← pow_mul]
    · push Not at h
      obtain ⟨i, j, hj, hij⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hz : f (x i + y j) = 0 := by simp only [f, if_neg hij]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [hz]
  have hsum : (∑ x : Fin 5 → G, ∑ y : Fin 5 → G,
      ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        (valid.card : ℝ) * (α⁻¹) ^ 15 := by
    simp_rw [hprod]
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  unfold t5 at key
  rw [hsum, le_div_iff₀ (by positivity), one_mul, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at key
  show α ^ 15 * (N : ℝ) ^ 10 ≤ (valid.card : ℝ)
  linarith [mul_comm ((Fintype.card G : ℝ) ^ 10) (α ^ 15)]

/-- **Green 12 for sets of density at least 5/28 with additive energy at least `1.062 |A|^4 / |G|`.** -/
theorem green_12_of_energy (A : Finset G) (hA : 5 * Fintype.card G ≤ 28 * A.card)
    (hE : 1.062 * (A.card : ℝ) ^ 4 ≤ Fintype.card G * (Finset.addEnergy A A : ℝ)) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAc : (0 : ℝ) < A.card := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast (by omega : 0 < A.card)
  have hA' : 5 * (Fintype.card G : ℝ) ≤ 28 * A.card := by exact_mod_cast hA
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set M : ℝ := (Fintype.card G : ℝ) / A.card with hM
  set y : ℝ := Fintype.card G * (Finset.addEnergy A A : ℝ) / (A.card : ℝ) ^ 4 with hy
  have hM0 : 0 < M := div_pos hN hAc
  have hM1 : M ≤ 28 / 5 := by rw [hM, div_le_iff₀ hAc]; linarith
  have hM2 : M ^ 2 ≤ 784 / 25 := by nlinarith
  have hy1 : 1.062 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; exact hE
  have h4 : (1.062 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy1 4
  have hq : (84.99 : ℝ) ≤ 9 * y ^ 2 + 100 * y - M ^ 2 := by nlinarith
  have h5 : (1.062 : ℝ) ^ 4 * 84.99 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - M ^ 2) :=
    mul_le_mul h4 hq (by norm_num) (by positivity)
  have h108 : (108 : ℝ) ≤ (1.062 : ℝ) ^ 4 * 84.99 := by norm_num
  exact green_12_of_energy_gen A (Finset.card_pos.mp (by exact_mod_cast hAc)) M y
    (by rw [hM]; field_simp) (by rw [hy]; field_simp) (by nlinarith) (by nlinarith)

/-- **Green 12 for every set, of any density, whose additive energy is at least `|A|^3 / 3`**
(and at least `1.016 |A|^4 / |G|`, which matters only above density 0.32). -/
theorem green_12_of_cube_energy (A : Finset G) (hA : A.Nonempty)
    (hE : (A.card : ℝ) ^ 3 ≤ 3 * (Finset.addEnergy A A : ℝ))
    (hE' : 1.016 * (A.card : ℝ) ^ 4 ≤ Fintype.card G * (Finset.addEnergy A A : ℝ)) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set M : ℝ := (Fintype.card G : ℝ) / A.card with hM
  set y : ℝ := Fintype.card G * (Finset.addEnergy A A : ℝ) / (A.card : ℝ) ^ 4 with hy
  have hM0 : 0 < M := div_pos hN hAc
  have hy1 : 1.016 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; exact hE'
  have hMy : M ≤ 3 * y := by
    rw [hM, hy, ← mul_div_assoc, div_le_div_iff₀ hAc (by positivity)]
    calc (Fintype.card G : ℝ) * (A.card : ℝ) ^ 4 = Fintype.card G * A.card * (A.card : ℝ) ^ 3 := by ring
      _ ≤ Fintype.card G * A.card * (3 * (Finset.addEnergy A A : ℝ)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  have hM2 : M ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  have h5 : (1.016 : ℝ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) hy1 5
  have h6 : M ^ 2 * y ^ 4 ≤ 9 * y ^ 2 * y ^ 4 := mul_le_mul_of_nonneg_right hM2 (by positivity)
  have h7 : (1.08 : ℝ) ≤ (1.016 : ℝ) ^ 5 := by norm_num
  exact green_12_of_energy_gen A hA M y (by rw [hM]; field_simp) (by rw [hy]; field_simp)
    (by nlinarith) (by nlinarith)


/-- Part S: Fourier side. -/
theorem small_x (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h5 : ∀ g, f g ≤ 5)
    (hmean : ∑ g, f g = Fintype.card G) (hx : c4 f ≤ 1.0501) : 1 ≤ t5 f := by
  have h : 1 ≤ Green12Trace.t5 f := Green12Trace.small_x f h0 h5 hmean hx
  exact h

theorem t5_ge_one (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h5 : ∀ g, f g ≤ 5)
    (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ t5 f := by
  by_cases hx : c4 f ≤ 1.0501
  · exact small_x f h0 h5 hmean hx
  · have hy : (1.0501 : ℝ) ≤ c4 f := le_of_lt (not_le.mp hx)
    refine le_trans ?_ (large_x f h0 h5 hmean)
    set y := c4 f
    have h4 : (1.0501 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hq : (89.93 : ℝ) ≤ 9 * y ^ 2 + 100 * y - 25 := by nlinarith
    have : (1.0501 : ℝ) ^ 4 * 89.93 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - 25) :=
      mul_le_mul h4 hq (by norm_num) (by positivity)
    have h108 : (108 : ℝ) ≤ (1.0501 : ℝ) ^ 4 * 89.93 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- Green 12 for every finite abelian group and every set of density at least 1/5. -/
theorem green_12_density_fifth (A : Finset G) (hA : Fintype.card G ≤ 5 * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  intro N α valid
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hAc : (0 : ℝ) < A.card := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast (by omega : 0 < A.card)
  have hα : 0 < α := div_pos hAc hN
  have hA' : (Fintype.card G : ℝ) ≤ 5 * A.card := by exact_mod_cast hA
  let f : G → ℝ := fun g => if g ∈ A then α⁻¹ else 0
  have h0 : ∀ g, 0 ≤ f g := by
    intro g; dsimp only [f]; split_ifs
    · exact (inv_pos.mpr hα).le
    · exact le_rfl
  have h5 : ∀ g, f g ≤ 5 := by
    intro g; dsimp only [f]; split_ifs
    · have : α⁻¹ = (Fintype.card G : ℝ) / A.card := by simp [α, N]
      rw [this, div_le_iff₀ hAc]; exact hA'
    · norm_num
  have hmean : ∑ g, f g = Fintype.card G := by
    simp only [f, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [α, N]; field_simp
  have key := t5_ge_one f h0 h5 hmean
  have hprod : ∀ x y : Fin 5 → G,
      (∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        if (∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), x i + y j ∈ A)
          then (α⁻¹) ^ 15 else 0 := by
    intro x y
    split_ifs with h
    · have : ∀ i : Fin 5, f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)) = α⁻¹ ^ 3 := by
        intro i
        have h1 := h i i (by simp); have h2 := h i (i + 1) (by simp); have h3 := h i (i + 2) (by simp)
        simp only [f, if_pos h1, if_pos h2, if_pos h3]; ring
      rw [Finset.prod_congr rfl (fun i _ => this i)]; simp [← pow_mul]
    · push Not at h
      obtain ⟨i, j, hj, hij⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hz : f (x i + y j) = 0 := by simp only [f, if_neg hij]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [hz]
  have hsum : (∑ x : Fin 5 → G, ∑ y : Fin 5 → G,
      ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        (valid.card : ℝ) * (α⁻¹) ^ 15 := by
    simp_rw [hprod]
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  unfold t5 at key
  rw [hsum, le_div_iff₀ (by positivity), one_mul, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at key
  show α ^ 15 * (N : ℝ) ^ 10 ≤ (valid.card : ℝ)
  linarith [mul_comm ((Fintype.card G : ℝ) ^ 10) (α ^ 15)]


/-- **The functional inequality for bounded functions, M = 6.** -/
theorem t5_ge_one_six (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 6)
    (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ t5 f := by
  by_cases hx : c4 f ≤ 1.0727
  · have h : 1 ≤ Green12Trace.t5 f := Green12Trace.small_x_six f h0 h6 hmean hx
    exact h
  · have hy : (1.0727 : ℝ) ≤ c4 f := le_of_lt (not_le.mp hx)
    refine le_trans ?_ (large_x_gen f 6 h0 h6 hmean (by nlinarith))
    set y := c4 f
    have h4 : (1.0727 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hq : (81.62 : ℝ) ≤ 9 * y ^ 2 + 100 * y - 36 := by nlinarith
    have : (1.0727 : ℝ) ^ 4 * 81.62 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - 36) :=
      mul_le_mul h4 hq (by norm_num) (by positivity)
    have h108 : (108 : ℝ) ≤ (1.0727 : ℝ) ^ 4 * 81.62 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- From functions with values in `[0,M]` to sets of density at least `1/M`
(the argument of `green_12_density_fifth`, with `M` free). -/
theorem green_12_of_bounded (M : ℝ)
    (hT : ∀ f : G → ℝ, (∀ g, 0 ≤ f g) → (∀ g, f g ≤ M) → ∑ g, f g = Fintype.card G → 1 ≤ t5 f)
    (A : Finset G) (hAne : A.Nonempty) (hA : (Fintype.card G : ℝ) ≤ M * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  intro N α valid
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hα : 0 < α := div_pos hAc hN
  let f : G → ℝ := fun g => if g ∈ A then α⁻¹ else 0
  have h0 : ∀ g, 0 ≤ f g := by
    intro g; dsimp only [f]; split_ifs
    · exact (inv_pos.mpr hα).le
    · exact le_rfl
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    nlinarith
  have h5 : ∀ g, f g ≤ M := by
    intro g; dsimp only [f]; split_ifs
    · have : α⁻¹ = (Fintype.card G : ℝ) / A.card := by simp [α, N]
      rw [this, div_le_iff₀ hAc]; exact hA
    · exact hM0
  have hmean : ∑ g, f g = Fintype.card G := by
    simp only [f, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    simp only [α, N]; field_simp
  have key := hT f h0 h5 hmean
  have hprod : ∀ x y : Fin 5 → G,
      (∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        if (∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), x i + y j ∈ A)
          then (α⁻¹) ^ 15 else 0 := by
    intro x y
    split_ifs with h
    · have : ∀ i : Fin 5, f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)) = α⁻¹ ^ 3 := by
        intro i
        have h1 := h i i (by simp); have h2 := h i (i + 1) (by simp); have h3 := h i (i + 2) (by simp)
        simp only [f, if_pos h1, if_pos h2, if_pos h3]; ring
      rw [Finset.prod_congr rfl (fun i _ => this i)]; simp [← pow_mul]
    · push Not at h
      obtain ⟨i, j, hj, hij⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hz : f (x i + y j) = 0 := by simp only [f, if_neg hij]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [hz]
  have hsum : (∑ x : Fin 5 → G, ∑ y : Fin 5 → G,
      ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))) =
        (valid.card : ℝ) * (α⁻¹) ^ 15 := by
    simp_rw [hprod]
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
  unfold t5 at key
  rw [hsum, le_div_iff₀ (by positivity), one_mul, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at key
  show α ^ 15 * (N : ℝ) ^ 10 ≤ (valid.card : ℝ)
  linarith [mul_comm ((Fintype.card G : ℝ) ^ 10) (α ^ 15)]

/-- **Green 12 for every finite abelian group and every set of density at least 1/6.** -/
theorem green_12_density_sixth (A : Finset G) (hA : Fintype.card G ≤ 6 * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < Fintype.card G := Fintype.card_pos
    omega
  exact green_12_of_bounded 6 t5_ge_one_six A hAne (by exact_mod_cast hA)

/-- **The functional inequality for bounded functions, M = 25/4.** -/
theorem t5_ge_one_625 (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 25 / 4)
    (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ t5 f := by
  by_cases hx : c4 f ≤ 1.0799
  · have h : 1 ≤ Green12Trace.t5 f := Green12Trace.small_x_625 f h0 h6 hmean hx
    exact h
  · have hy : (1.0799 : ℝ) ≤ c4 f := le_of_lt (not_le.mp hx)
    refine le_trans ?_ (large_x_gen f (25 / 4) h0 h6 hmean (by nlinarith))
    set y := c4 f
    have h4 : (1.0799 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hq : (79.42 : ℝ) ≤ 9 * y ^ 2 + 100 * y - (25 / 4) ^ 2 := by nlinarith
    have : (1.0799 : ℝ) ^ 4 * 79.42 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - (25 / 4) ^ 2) :=
      mul_le_mul h4 hq (by norm_num) (by positivity)
    have h108 : (108 : ℝ) ≤ (1.0799 : ℝ) ^ 4 * 79.42 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- **Green 12 for every finite abelian group and every set of density at least 4/25.** -/
theorem green_12_density_four_twentyfifths (A : Finset G) (hA : 4 * Fintype.card G ≤ 25 * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hA' : (4 : ℝ) * Fintype.card G ≤ 25 * A.card := by exact_mod_cast hA
  exact green_12_of_bounded (25 / 4) t5_ge_one_625 A hAne (by linarith)

/-- **The functional inequality for bounded functions, M = 20/3.** -/
theorem t5_ge_one_667 (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 20 / 3)
    (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ t5 f := by
  by_cases hx : c4 f ≤ 1.0932
  · have h : 1 ≤ Green12Trace.t5 f := Green12Trace.small_x_667 f h0 h6 hmean hx
    exact h
  · have hy : (1.0932 : ℝ) ≤ c4 f := le_of_lt (not_le.mp hx)
    refine le_trans ?_ (large_x_gen f (20 / 3) h0 h6 hmean (by nlinarith))
    set y := c4 f
    have h4 : (1.0932 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hq : (75.63 : ℝ) ≤ 9 * y ^ 2 + 100 * y - (20 / 3) ^ 2 := by nlinarith
    have : (1.0932 : ℝ) ^ 4 * 75.63 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - (20 / 3) ^ 2) :=
      mul_le_mul h4 hq (by norm_num) (by positivity)
    have h108 : (108 : ℝ) ≤ (1.0932 : ℝ) ^ 4 * 75.63 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- **Green 12 for every finite abelian group and every set of density at least 3/20.** -/
theorem green_12_density_three_twentieths (A : Finset G) (hA : 3 * Fintype.card G ≤ 20 * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hA' : (3 : ℝ) * Fintype.card G ≤ 20 * A.card := by exact_mod_cast hA
  exact green_12_of_bounded (20 / 3) t5_ge_one_667 A hAne (by linarith)

/-- **The functional inequality for bounded functions, M = 7.** -/
theorem t5_ge_one_seven (f : G → ℝ) (h0 : ∀ g, 0 ≤ f g) (h6 : ∀ g, f g ≤ 7)
    (hmean : ∑ g, f g = Fintype.card G) : 1 ≤ t5 f := by
  by_cases hx : c4 f ≤ 1.105
  · have h : 1 ≤ Green12Trace.t5 f := Green12Trace.small_x_7 f h0 h6 hmean hx
    exact h
  · have hy : (1.105 : ℝ) ≤ c4 f := le_of_lt (not_le.mp hx)
    refine le_trans ?_ (large_x_gen f 7 h0 h6 hmean (by nlinarith))
    set y := c4 f
    have h4 : (1.105 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hq : (72.489 : ℝ) ≤ 9 * y ^ 2 + 100 * y - 7 ^ 2 := by nlinarith
    have : (1.105 : ℝ) ^ 4 * 72.489 ≤ y ^ 4 * (9 * y ^ 2 + 100 * y - 7 ^ 2) :=
      mul_le_mul h4 hq (by norm_num) (by positivity)
    have h108 : (108 : ℝ) ≤ (1.105 : ℝ) ^ 4 * 72.489 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- **Green 12 for every finite abelian group and every set of density at least 1/7.** -/
theorem green_12_density_seventh (A : Finset G) (hA : Fintype.card G ≤ 7 * A.card) :
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < Fintype.card G := Fintype.card_pos
    omega
  have hA' : (Fintype.card G : ℝ) ≤ 7 * A.card := by exact_mod_cast hA
  exact green_12_of_bounded 7 t5_ge_one_seven A hAne hA'

end Green12Density5

namespace Green12

open Finset

/--
Let $G$ be an abelian group of size $N$, and let $A \subset G$ have density $\alpha \ge 1/7$.
Then there are at least $\alpha^{15} N^{10}$ tuples $(x_1, \dots, x_5, y_1, \dots, y_5) \in G^{10}$
such that $x_i + y_j \in A$ whenever $j \in \{i, i+1, i+2\}$, indices modulo 5.
-/
theorem green_12_of_density_ge_one_seventh :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
    ∀ (A : Finset G), Fintype.card G ≤ 7 * A.card →
    let N := Fintype.card G
    let α := (A.card : ℝ) / N
    let valid_tuples : Finset ((Fin 5 → G) × (Fin 5 → G)) := Finset.univ.filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)
    (valid_tuples.card : ℝ) ≥ α ^ 15 * (N : ℝ) ^ 10 := by
  intro G _ _ _ A h
  exact Green12Density5.green_12_density_seventh A h

end Green12
