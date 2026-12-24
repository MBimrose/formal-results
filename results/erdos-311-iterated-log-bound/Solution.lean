/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
The definition `Erdos311.delta` is copied unchanged from
FormalConjectures/ErdosProblems/311.lean. The theorems below are not part of that file.
-/
module

public import Mathlib
public import Solution.Base

/-!
# Unit fraction sums near 1: an upper bound with iterated logarithms (Erdős Problem 311)

`Erdos311.delta N` is the least non-zero distance from 1 to a sum of distinct unit fractions with
denominators at most `N`. For every fixed depth `k ≥ 1` the main theorem gives `c > 0` and `N₀` with
`delta N ≤ exp (-c * N / (log N * log log N * ... * log^(k) N * (log^(k+1) N) ^ 2))` for all `N ≥ N₀`.
The case `k = 1` is stated separately: `delta N ≤ exp (-c * N / (log N * (log log N) ^ 2))`.

These are upper bounds only. They do not decide whether `-log (delta N) / N` has a limit.
-/

@[expose] public section

open scoped BigOperators Nat Topology
open Finset Real Filter Topology Erdos311FinalAssembly


/-!
# Bootstrap shortcut for Erdos 311

Based on `Solution/Base.lean`.  We generalize its assembly to an
arbitrary target residue `s / lcm(1..S)` and then bootstrap the base pool at a
smaller scale.  Liu--Sawhney is credited for the overall method/plan direction.
-/

open scoped BigOperators

set_option maxHeartbeats 1000000

namespace Erdos311Bootstrap

open Erdos311AssemblyGlobal

lemma modEq_pow_succ_of_div_mod
    {p r T s Tq sq S : ℕ}
    (hmod : T ≡ s [MOD p ^ r])
    (hT : T = p ^ r * Tq + T % p ^ r)
    (hs : s = p ^ r * sq + s % p ^ r)
    (hpmod : Tq + S ≡ sq [MOD p]) :
    T + p ^ r * S ≡ s [MOD p ^ (r + 1)] := by
  have hrem : T % p ^ r = s % p ^ r := hmod
  have h1 : p ^ r * (Tq + S) ≡ p ^ r * sq [MOD p ^ r * p] := by
    simpa [mul_assoc] using Nat.ModEq.mul_left' (n := p) (c := p ^ r) hpmod
  have h1' : p ^ r * (Tq + S) ≡ p ^ r * sq [MOD p ^ (r + 1)] := by
    simpa [pow_succ, mul_comm] using h1
  have h2 := Nat.ModEq.add_right (T % p ^ r) h1'
  have hT' : T + p ^ r * S = p ^ r * (Tq + S) + T % p ^ r := by
    conv_lhs => rw [hT]
    ring
  have hs' : s = p ^ r * sq + T % p ^ r := by
    calc s = p ^ r * sq + s % p ^ r := hs
      _ = p ^ r * sq + T % p ^ r := by rw [hrem]
  rw [hT', hs']
  exact h2

lemma processLevel_target
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    {p a r T s : ℕ} (hp : p.Prime) (hpS : p ≤ S)
    (ha1 : 1 ≤ a) (hae : a ≤ p.log S)
    (hr : r = p.log S - a) (hmod : T ≡ s [MOD p ^ r]) :
    ∃ (K : Finset ℕ) (T' : ℕ),
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ N) ∧
      (∀ k ∈ K, k ∣ Nat.lcmUpto S / p ^ p.log S) ∧
      T' = T + ∑ k ∈ K, qnumer S (p, a, k) ∧
      T' ≡ s [MOD p ^ (r + 1)] ∧
      (∑ k ∈ K, (1 : ℝ) / ((p ^ a * k : ℕ) : ℝ))
        ≤ (1 : ℝ) / (p : ℝ) ^ a * c p a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let e : ℕ := p.log S
  let mp : ℕ := Nat.lcmUpto S / p ^ e
  have hmp_dvd : p ^ e * mp = Nat.lcmUpto S := by
    simpa [mp, e] using pow_log_mul_div_lcmUpto S p hp
  have hmp_not : ¬ p ∣ mp := by
    simpa [mp, e] using prime_not_dvd_div_lcmUpto S p hp
  let Tq : ℕ := T / p ^ r
  let sq : ℕ := s / p ^ r
  let target : ZMod p :=
    (((sq : ℕ) : ZMod p) - ((Tq : ℕ) : ZMod p))
  let rZ : ZMod p := target * ((mp : ℕ) : ZMod p)⁻¹
  have hmpz : ((mp : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hz' : (((mp : ℕ) : ℤ) : ZMod p) = 0 := by simpa using hz
    have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((mp : ℕ) : ℤ) p).mp hz'
    have hdvd : p ∣ mp := by exact_mod_cast hdz
    exact hmp_not hdvd
  obtain ⟨K, hKadm, hKinv, hKcost⟩ := hO p a hp ha1 (by simpa [e] using hae) rZ
  have hKfac : ∀ k ∈ K, ∀ q : ℕ, q.Prime → q ∣ k → q < p :=
    fun k hk q hq hqk => (hKadm k hk).2.2.1 q hq hqk
  have hKdvd_mp : ∀ k ∈ K, k ∣ mp := by
    intro k hk
    have hk1 : 1 ≤ k := (hKadm k hk).1
    have hkS : k ≤ S := (hKadm k hk).2.1
    have hpk : ¬ p ∣ k := prime_not_dvd_of_factors_lt hp (hKfac k hk)
    have hkQ : k ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le hk1 hkS
    simpa [mp, e] using dvd_div_pow_log_of_not_dvd hp hkQ hpk
  have hqnumer_eq : ∀ k ∈ K, qnumer S (p, a, k) = p ^ r * (mp / k) := by
    intro k hk
    have hkMp : k ∣ mp := hKdvd_mp k hk
    have hMp_eq : k * (mp / k) = mp := Nat.mul_div_cancel' hkMp
    have heq : e = a + r := by omega
    have hprod : (p ^ a * k) * (p ^ r * (mp / k)) = Nat.lcmUpto S := by
      calc
        (p ^ a * k) * (p ^ r * (mp / k))
            = (p ^ a * p ^ r) * (k * (mp / k)) := by ring
        _ = p ^ (a + r) * mp := by rw [← pow_add, hMp_eq]
        _ = p ^ e * mp := by rw [heq]
        _ = Nat.lcmUpto S := by simpa [e] using hmp_dvd
    unfold qnumer
    simp only [denom]
    have hpos : 0 < p ^ a * k := by
      have hk1 : 1 ≤ k := (hKadm k hk).1
      exact Nat.mul_pos (pow_pos hp.pos a) (by omega)
    have hdvd : p ^ a * k ∣ Nat.lcmUpto S := by
      rw [← hprod]
      exact dvd_mul_right _ _
    exact (Nat.div_eq_iff_eq_mul_left hpos hdvd).mpr (by rw [hprod.symm, mul_comm])
  have hsum_qnumer :
      (∑ k ∈ K, qnumer S (p, a, k)) = p ^ r * (∑ k ∈ K, mp / k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact hqnumer_eq k hk
  have hsum_inv_mul : ((mp : ℕ) : ZMod p) *
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = target := by
    rw [hKinv]
    simp only [rZ]
    calc
      ((mp : ℕ) : ZMod p) * (target * (((mp : ℕ) : ZMod p)⁻¹))
          = target * (((mp : ℕ) : ZMod p) * (((mp : ℕ) : ZMod p)⁻¹)) := by ring
      _ = target := by rw [mul_inv_cancel₀ hmpz, mul_one]
  have hsum_div_cast :
      (∑ k ∈ K, ((mp / k : ℕ) : ZMod p)) = target := by
    rw [← hsum_inv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpk : ¬ p ∣ k := prime_not_dvd_of_factors_lt hp (hKfac k hk)
    have hkz : ((k : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hz' : (((k : ℕ) : ℤ) : ZMod p) = 0 := by simpa using hz
      have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℕ) : ℤ) p).mp hz'
      have hdvd : p ∣ k := by exact_mod_cast hdz
      exact hkpk hdvd
    have hkMp : k ∣ mp := hKdvd_mp k hk
    have hMp_eq : mp = k * (mp / k) := (Nat.mul_div_cancel' hkMp).symm
    have hcast : ((mp : ℕ) : ZMod p) =
        ((k : ℕ) : ZMod p) * (((mp / k : ℕ)) : ZMod p) := by
      conv_lhs => rw [hMp_eq]
      push_cast
      ring
    rw [hcast]
    field_simp [hkz]
  have hz_eq : ((Tq + ∑ k ∈ K, mp / k : ℕ) : ZMod p) = (sq : ℕ) := by
    rw [Nat.cast_add]
    have hsum_cast : (((∑ k ∈ K, mp / k : ℕ) : ℕ) : ZMod p)
        = ∑ k ∈ K, ((mp / k : ℕ) : ZMod p) :=
      map_sum (Nat.castAddMonoidHom (ZMod p)) _ _
    rw [hsum_cast, hsum_div_cast]
    simp only [target]
    ring
  have hpmod : Tq + ∑ k ∈ K, mp / k ≡ sq [MOD p] :=
    (ZMod.natCast_eq_natCast_iff' (Tq + ∑ k ∈ K, mp / k) sq p).mp hz_eq
  have hT_decomp : T = p ^ r * Tq + T % p ^ r := by
    have h := Nat.div_add_mod T (p ^ r)
    dsimp [Tq]
    exact h.symm
  have hs_decomp : s = p ^ r * sq + s % p ^ r := by
    have h := Nat.div_add_mod s (p ^ r)
    dsimp [sq]
    exact h.symm
  have hT'_mod : T + ∑ k ∈ K, qnumer S (p, a, k) ≡ s [MOD p ^ (r + 1)] := by
    rw [hsum_qnumer]
    exact modEq_pow_succ_of_div_mod hmod hT_decomp hs_decomp hpmod
  refine ⟨K, T + ∑ k ∈ K, qnumer S (p, a, k), hKadm, hKdvd_mp, rfl, hT'_mod, ?_⟩
  have hcost_eq :
      (∑ k ∈ K, (1 : ℝ) / ((p ^ a * k : ℕ) : ℝ))
        = (1 : ℝ) / (p : ℝ) ^ a * (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : (k : ℝ) ≠ 0 := by
      have hk1 : 1 ≤ k := (hKadm k hk).1
      exact_mod_cast (show k ≠ 0 by omega)
    have hppos : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast
    field_simp [hkpos, hppos]
  calc
    (∑ k ∈ K, (1 : ℝ) / ((p ^ a * k : ℕ) : ℝ))
        = (1 : ℝ) / (p : ℝ) ^ a * (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) := hcost_eq
    _ ≤ (1 : ℝ) / (p : ℝ) ^ a * c p a := by gcongr

end Erdos311Bootstrap

namespace Erdos311Bootstrap

open Erdos311AssemblyGlobal

lemma adjustPrime_target
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    {p : ℕ} (hp : p.Prime) (hpS : p ≤ S) (T s : ℕ) :
    ∃ (A : Finset (ℕ × ℕ × ℕ)) (T' : ℕ),
      (∀ x ∈ A, x.1 = p ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ p.log S ∧
        1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ x.2.2 → q < p) ∧
        p ^ x.2.1 * x.2.2 ≤ N) ∧
      T' = T + ∑ x ∈ A, qnumer S x ∧
      T' ≡ s [MOD p ^ p.log S] ∧
      (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ)) ≤ primeCost S c p := by
  classical
  let e : ℕ := p.log S
  have hmain : ∀ r : ℕ, r ≤ e →
      ∃ (A : Finset (ℕ × ℕ × ℕ)) (T' : ℕ),
        (∀ x ∈ A, x.1 = p ∧ e - r + 1 ≤ x.2.1 ∧ x.2.1 ≤ e ∧
          1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
          (∀ q : ℕ, q.Prime → q ∣ x.2.2 → q < p) ∧
          p ^ x.2.1 * x.2.2 ≤ N) ∧
        T' = T + ∑ x ∈ A, qnumer S x ∧
        T' ≡ s [MOD p ^ r] ∧
        (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
          ≤ ∑ i ∈ Finset.range r,
              (1 : ℝ) / (p : ℝ) ^ (e - i) * c p (e - i) := by
    intro r hr
    induction r with
    | zero =>
        refine ⟨∅, T, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · unfold Nat.ModEq
          rw [pow_zero, Nat.mod_one, Nat.mod_one]
        · simp
    | succ r ih =>
        have hrle : r ≤ e := by omega
        obtain ⟨A, T1, hAprop, hT1eq, hmod, hcost⟩ := ih hrle
        let a : ℕ := e - r
        have ha1 : 1 ≤ a := by omega
        have hae : a ≤ e := by omega
        have hae_log : a ≤ p.log S := by simpa [e] using hae
        have hr_eq : r = p.log S - a := by simp [a, e]; omega
        obtain ⟨K, T2, hKadm, hKdvd, hT2eq, hmod2, hKcost⟩ :=
          processLevel_target hO hp hpS ha1 hae_log hr_eq hmod
        let A2 : Finset (ℕ × ℕ × ℕ) := K.image (fun k => (p, a, k))
        have hA2prop : ∀ x ∈ A2,
            x.1 = p ∧ e - (r + 1) + 1 ≤ x.2.1 ∧ x.2.1 ≤ e ∧
            1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
            (∀ q : ℕ, q.Prime → q ∣ x.2.2 → q < p) ∧
            p ^ x.2.1 * x.2.2 ≤ N := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hkdat := hKadm k hk
          have harith : e - (r + 1) + 1 = a := by omega
          refine ⟨rfl, ?_, ?_, hkdat.1, hkdat.2.1, hkdat.2.2.1, hkdat.2.2.2⟩
          · simp [harith, a]
          · simp [a]
        have hdisj : Disjoint A A2 := by
          rw [Finset.disjoint_left]
          intro x hxA hxA2
          have hlow : e - r + 1 ≤ x.2.1 := (hAprop x hxA).2.1
          rcases Finset.mem_image.mp hxA2 with ⟨k, hk, rfl⟩
          simp only [a] at hlow
          omega
        have hA2_sum_q : (∑ x ∈ A2, qnumer S x)
            = ∑ k ∈ K, qnumer S (p, a, k) := by
          unfold A2
          rw [Finset.sum_image]
          intro k1 hk1 k2 hk2 h
          exact congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
        have hA2_sum_cost : (∑ x ∈ A2, (1 : ℝ) / ((denom x : ℕ) : ℝ))
            = ∑ k ∈ K, (1 : ℝ) / ((p ^ a * k : ℕ) : ℝ) := by
          unfold A2
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro k hk
            simp [denom]
          · intro k1 hk1 k2 hk2 h
            exact congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
        refine ⟨A ∪ A2, T2, ?_, ?_, hmod2, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxA2
          · have hpA := hAprop x hxA
            refine ⟨hpA.1, ?_, ?_, hpA.2.2.2.1, hpA.2.2.2.2.1,
              hpA.2.2.2.2.2.1, hpA.2.2.2.2.2.2⟩
            · omega
            · exact hpA.2.2.1
          · have hp2 := hA2prop x hxA2
            refine ⟨hp2.1, hp2.2.1, ?_, hp2.2.2.2.1, hp2.2.2.2.2.1,
              hp2.2.2.2.2.2.1, hp2.2.2.2.2.2.2⟩
            simp [e] at hp2 ⊢; omega
        · rw [hT2eq, hT1eq, Finset.sum_union hdisj, hA2_sum_q]
          ring
        · rw [Finset.sum_union hdisj, hA2_sum_cost, Finset.sum_range_succ]
          have hterm : (1 : ℝ) / (p : ℝ) ^ (e - r) * c p (e - r)
              = (1 : ℝ) / (p : ℝ) ^ a * c p a := by simp [a]
          rw [hterm]
          exact add_le_add hcost hKcost
  obtain ⟨A, T', hAprop, hT'eq, hmod, hcost⟩ := hmain e le_rfl
  refine ⟨A, T', ?_, hT'eq, ?_, ?_⟩
  · intro x hx
    have hx' := hAprop x hx
    have hlow : e - e + 1 ≤ x.2.1 := hx'.2.1
    have hlow1 : 1 ≤ x.2.1 := by omega
    have hle_e : x.2.1 ≤ p.log S := by simpa [e] using hx'.2.2.1
    refine ⟨hx'.1, hlow1, hle_e, hx'.2.2.2.1, hx'.2.2.2.2.1,
      hx'.2.2.2.2.2.1, hx'.2.2.2.2.2.2⟩
  · simpa [e] using hmod
  · calc
      (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
          ≤ ∑ i ∈ Finset.range e,
              (1 : ℝ) / (p : ℝ) ^ (e - i) * c p (e - i) := hcost
      _ = primeCost S c p := sum_range_primeCost S p c

def StageInvariantT (S N : ℕ) (c : ℕ → ℕ → ℝ) (P : Finset ℕ) (s : ℕ) : Prop :=
  ∃ (A : Finset (ℕ × ℕ × ℕ)) (T : ℕ),
    (∀ x ∈ A, x.1 ∈ P) ∧
    (∀ x ∈ A, x.1.Prime ∧ x.1 ≤ S ∧
      1 ≤ x.2.1 ∧ x.2.1 ≤ x.1.log S ∧
      1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
      (∀ r : ℕ, r.Prime → r ∣ x.2.2 → r < x.1) ∧
      x.1 ^ x.2.1 * x.2.2 ≤ N) ∧
    T = ∑ x ∈ A, qnumer S x ∧
    (∀ q ∈ P, T ≡ s [MOD q ^ q.log S]) ∧
    (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
      ≤ ∑ q ∈ P, primeCost S c q

theorem stageInvariantT_primesLE
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c) (s : ℕ) :
    StageInvariantT S N c (Nat.primesLE S) s := by
  classical
  have hmain : ∀ P : Finset ℕ, P ⊆ Nat.primesLE S →
      StageInvariantT S N c P s := by
    intro P
    induction P using Finset.induction_on_min with
    | empty =>
        intro _
        refine ⟨∅, 0, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        · simp
        · simp
    | insert p ss hlt ih =>
        intro hsub
        have hp_mem : p ∈ Nat.primesLE S :=
          hsub (Finset.mem_insert_self p ss)
        have hp : p.Prime := Nat.prime_of_mem_primesLE hp_mem
        have hpS : p ≤ S := Nat.le_of_mem_primesLE hp_mem
        have hs_sub : ss ⊆ Nat.primesLE S :=
          fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have hps : p ∉ ss := by
          intro hps
          have h := hlt p hps
          exact lt_irrefl p h
        obtain ⟨A, T, hA_mem, hA_adm, hT, hmod, hcost⟩ := ih hs_sub
        obtain ⟨Ap, Tp, hAp_adm, hAp_sum, hmodp, hcostp⟩ :=
          adjustPrime_target hO hp hpS T s
        let Tn : ℕ := T + ∑ x ∈ Ap, qnumer S x
        have hTn_eq : Tn = T + ∑ x ∈ Ap, qnumer S x := rfl
        have hTp_eq : Tp = Tn := hAp_sum
        have hmodp' : Tn ≡ s [MOD p ^ p.log S] := by simpa [hTp_eq] using hmodp
        have hdisj : Disjoint A Ap := by
          rw [Finset.disjoint_left]
          intro x hxA hxAp
          have hpA : x.1 ∈ ss := hA_mem x hxA
          have hpAp : x.1 = p := (hAp_adm x hxAp).1
          rw [hpAp] at hpA
          exact hps hpA
        refine ⟨A ∪ Ap, Tn, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxAp
          · exact Finset.mem_insert_of_mem (hA_mem x hxA)
          · rw [(hAp_adm x hxAp).1]
            exact Finset.mem_insert_self p ss
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxAp
          · have ha := hA_adm x hxA
            refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1,
              ha.2.2.2.2.2.1, ha.2.2.2.2.2.2⟩
          · have ha := hAp_adm x hxAp
            refine ⟨?_, ?_, ha.2.1, ?_, ha.2.2.2.1, ha.2.2.2.2.1, ?_, ?_⟩
            · rw [ha.1]; exact hp
            · rw [ha.1]; exact hpS
            · rw [ha.1]; exact ha.2.2.1
            · intro r hr hdiv; rw [ha.1]; exact ha.2.2.2.2.2.1 r hr hdiv
            · rw [ha.1]; exact ha.2.2.2.2.2.2
        · rw [hTn_eq, hT, Finset.sum_union hdisj]
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hmodp'
          · have hqs_sub : q ∈ Nat.primesLE S := hs_sub hqs
            have hqprime : q.Prime := Nat.prime_of_mem_primesLE hqs_sub
            have hpq : p < q := hlt q hqs
            have hqold : T ≡ s [MOD q ^ q.log S] := hmod q hqs
            have hqsum : q ^ q.log S ∣ ∑ x ∈ Ap, qnumer S x := by
              apply Finset.dvd_sum
              intro x hx
              rcases x with ⟨r, a, k⟩
              have hxdata := hAp_adm (r, a, k) hx
              have hrp : r = p := hxdata.1
              subst r
              have hkS : k ≤ S := hxdata.2.2.2.2.1
              have hk1 : 1 ≤ k := hxdata.2.2.2.1
              have hfac : ∀ t : ℕ, t.Prime → t ∣ k → t < p :=
                hxdata.2.2.2.2.2.1
              have ha : 1 ≤ a := hxdata.2.1
              have hsumdiv : q ^ q.log S ∣ qnumer S (p, a, k) :=
                pow_log_dvd_qnumer_of_prime_lt hqprime hp hpS hpq ha
                  hxdata.2.2.1 hk1 hkS hfac
              simpa using hsumdiv
            have hqrem : (∑ x ∈ Ap, qnumer S x) % (q ^ q.log S) = 0 :=
              Nat.mod_eq_zero_of_dvd hqsum
            show Tn % (q ^ q.log S) = s % (q ^ q.log S)
            rw [hTn_eq, Nat.add_mod, hqrem, add_zero]
            simpa [Nat.ModEq] using hqold
        · rw [Finset.sum_union hdisj]
          calc
            (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                + (∑ x ∈ Ap, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                ≤ (∑ q ∈ ss, primeCost S c q) + primeCost S c p :=
              add_le_add hcost hcostp
            _ = (∑ q ∈ insert p ss, primeCost S c q) := by
              rw [Finset.sum_insert hps]
              ring
  exact hmain (Nat.primesLE S) (fun _ hx => hx)

lemma lcmUpto_modEq_of_prime_modEq
    {S T s : ℕ} (hslt : s < Nat.lcmUpto S)
    (h : ∀ q ∈ Nat.primesLE S, T ≡ s [MOD q ^ q.log S]) :
    T ≡ s [MOD Nat.lcmUpto S] := by
  classical
  let M : ℕ := Nat.lcmUpto S
  have hMpos : 0 < M := Nat.lcmUpto_pos S
  have hMne : M ≠ 0 := Nat.lcmUpto_ne_zero S
  have hYpos : 0 < T + (M - s) := by
    have hMs : 0 < M - s := Nat.sub_pos_of_lt hslt
    omega
  have hpowdvd : ∀ q ∈ Nat.primesLE S, q ^ q.log S ∣
      (T + (M - s) - 1) + 1 := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primesLE hq
    have hMdiv : q ^ q.log S ∣ M := pow_log_dvd_lcmUpto hqprime
    have hqpowpos : 0 < q ^ q.log S := pow_pos hqprime.pos _
    have hz : ((T + (M - s) : ℕ) : ZMod (q ^ q.log S)) = 0 := by
      have hMzero : ((M : ℕ) : ZMod (q ^ q.log S)) = 0 :=
        (ZMod.natCast_eq_zero_iff M (q ^ q.log S)).mpr hMdiv
      have hTs : ((T : ℕ) : ZMod (q ^ q.log S)) =
          (s : ZMod (q ^ q.log S)) :=
        (ZMod.natCast_eq_natCast_iff T s (q ^ q.log S)).mpr (h q hq)
      have hsle : s ≤ M := le_of_lt hslt
      rw [Nat.cast_add, Nat.cast_sub hsle, hMzero, hTs]
      ring
    have hdiv := (ZMod.natCast_eq_zero_iff (T + (M - s)) (q ^ q.log S)).mp hz
    have hsub : T + (M - s) - 1 + 1 = T + (M - s) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hYpos)
    rwa [hsub]
  have hMdvdY : M ∣ T + (M - s) := by
    have h0 : M ∣ T + (M - s) - 1 + 1 := by
      simpa [M] using lcmUpto_dvd_of_prime_powers hpowdvd
    have hsub : T + (M - s) - 1 + 1 = T + (M - s) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hYpos)
    rwa [hsub] at h0
  have hzM : ((T : ℕ) : ZMod M) = (s : ZMod M) := by
    have hYzero : ((T + (M - s) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff (T + (M - s)) M).mpr hMdvdY
    have hMzero : ((M : ℕ) : ZMod M) = 0 := by
      rw [ZMod.natCast_self]
    have hsle : s ≤ M := le_of_lt hslt
    rw [Nat.cast_add, Nat.cast_sub hsle, hMzero] at hYzero
    linear_combination hYzero
  exact (ZMod.natCast_eq_natCast_iff T s M).mp hzM

theorem poolOracle_assembly_target
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    (hcost : totalCost S c < 3 / 2)
    {s : ℕ} (hslo : (Nat.lcmUpto S : ℝ) / 2 < (s : ℝ))
    (hshi : s < Nat.lcmUpto S) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
      (∀ n ∈ B, n ≤ N) ∧
      (∑ n ∈ B, Nat.lcmUpto S / n) = s := by
  classical
  let M : ℕ := Nat.lcmUpto S
  have hMpos : 0 < M := Nat.lcmUpto_pos S
  have hMne : M ≠ 0 := Nat.lcmUpto_ne_zero S
  have hMreal_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hMrealne : (M : ℝ) ≠ 0 := by exact_mod_cast hMne
  obtain ⟨A, T, hA_mem, hA_adm, hT, hmodP, hcostA⟩ :=
    stageInvariantT_primesLE hO s
  have hmodM : T ≡ s [MOD M] := by
    apply lcmUpto_modEq_of_prime_modEq hshi
    intro q hq
    exact hmodP q hq
  have hden_pos : ∀ x ∈ A, 0 < denom x := by
    intro x hx
    have ha := hA_adm x hx
    exact denom_pos ha.1 ha.2.2.1 ha.2.2.2.2.1
  have hden_dvd : ∀ x ∈ A, denom x ∣ M := by
    intro x hx
    have ha := hA_adm x hx
    exact denom_dvd_lcmUpto ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
      ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
  have hT_cast : (T : ℝ)
      = ∑ x ∈ A, (M : ℝ) / ((denom x : ℕ) : ℝ) := by
    rw [hT]
    have hcast_sum :
        (((∑ x ∈ A, qnumer S x : ℕ) : ℕ) : ℝ)
          = ∑ x ∈ A, ((qnumer S x : ℕ) : ℝ) :=
      map_sum (Nat.castRingHom ℝ) (fun x => qnumer S x) A
    rw [hcast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    unfold qnumer
    have hdne : ((denom x : ℕ) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.ne_of_gt (hden_pos x hx))
    exact Nat.cast_div (hden_dvd x hx) hdne
  have hdivT : (T : ℝ) / (M : ℝ)
      = ∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ) := by
    rw [hT_cast, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    have hdne : ((denom x : ℕ) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.ne_of_gt (hden_pos x hx))
    field_simp [hMrealne, hdne]
  have hcost_total :
      (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ)) ≤ totalCost S c := by
    simpa [totalCost] using hcostA
  have hdivT_lt : (T : ℝ) / (M : ℝ) < 3 / 2 :=
    lt_of_le_of_lt (by rw [hdivT]; exact hcost_total) hcost
  have hTlt : (T : ℝ) < 3 / 2 * (M : ℝ) := by
    have := (div_lt_iff₀ hMreal_pos).mp hdivT_lt
    simpa [mul_comm] using this
  have hmodNat : T % M = s % M := hmodM
  have hsmod : s % M = s := Nat.mod_eq_of_lt hshi
  have hTdecomp : T = M * (T / M) + T % M := by
    have h := Nat.div_add_mod T M
    have hmul : T / M * M = M * (T / M) := Nat.mul_comm _ _
    omega
  have hT_s : T = M * (T / M) + s := by
    calc T = M * (T / M) + T % M := hTdecomp
      _ = M * (T / M) + s := by rw [hmodNat, hsmod]
  have hT_eq : T = s := by
    by_cases hTM : T < M
    · have hTmod : T % M = T := Nat.mod_eq_of_lt hTM
      rw [hmodNat, hsmod] at hTmod
      exact hTmod.symm
    · have hge : M ≤ T := Nat.le_of_not_gt hTM
      have hdiv1 : 1 ≤ T / M := (Nat.le_div_iff_mul_le hMpos).mpr (by simpa using hge)
      have hTgeNat : M + s ≤ T := by
        rw [hT_s]
        have hm := Nat.mul_le_mul_left M hdiv1
        have hm' : M ≤ M * (T / M) := by simpa using hm
        exact Nat.add_le_add_right hm' s
      have hTge : (M : ℝ) + (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTgeNat
      have hs_gt : (M : ℝ) / 2 < (s : ℝ) := hslo
      linarith [show (T : ℝ) < 3 / 2 * (M : ℝ) from hTlt, hTge, hs_gt]
  have hsum_B_nat : ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ M) ∧
      (∀ n ∈ B, n ≤ N) ∧
      (∑ n ∈ B, M / n) = s := by
    let B : Finset ℕ := A.image denom
    have hinj : Set.InjOn denom (A : Set (ℕ × ℕ × ℕ)) := by
      intro x hx y hy hxy
      exact denom_injective_on A
        (fun z hz => (hA_adm z hz).1)
        (fun z hz => (hA_adm z hz).2.2.1)
        (fun z hz => (hA_adm z hz).2.2.2.1)
        (fun z hz => (hA_adm z hz).2.2.2.2.1)
        (fun z hz => (hA_adm z hz).2.2.2.2.2.1)
        (fun z hz => (hA_adm z hz).2.2.2.2.2.2.1)
        x hx y hy hxy
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      have ha := hA_adm x hx
      have hp2 : 2 ≤ x.1 := ha.1.two_le
      have hpow : x.1 ≤ x.1 ^ x.2.1 := by
        calc x.1 = x.1 ^ 1 := (pow_one x.1).symm
          _ ≤ x.1 ^ x.2.1 := by
            apply Nat.pow_le_pow_right
            · have := ha.1.pos; omega
            · exact ha.2.2.1
      have hmul : x.1 ^ x.2.1 ≤ x.1 ^ x.2.1 * x.2.2 :=
        Nat.le_mul_of_pos_right (x.1 ^ x.2.1) ha.2.2.2.2.1
      unfold denom
      omega
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      exact hden_dvd x hx
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      have ha := hA_adm x hx
      unfold denom
      simpa using ha.2.2.2.2.2.2.2
    · have hsum : (∑ n ∈ B, M / n) = T := by
        rw [hT]
        unfold B
        rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
        apply Finset.sum_congr rfl
        intro x hx
        unfold qnumer
        rfl
      rw [hsum, hT_eq]
  exact hsum_B_nat

end Erdos311Bootstrap

namespace Erdos311Bootstrap

open Erdos311AssemblyGlobal

/-- Endpoint-complete arbitrary fraction representation at the base scale:
every `a` with `M/2 < a ≤ M` (where `M = lcmUpto r`) is represented by
distinct unit fractions with denominators in `[2, r * W r]` dividing `M`.
This covers the endpoint `a = M`. -/
theorem arbitraryFractionAt_baseOracle_endpoint
    {r : ℕ} (hr : Real.exp 1000 ≤ (r : ℝ)) :
    ∀ a : ℕ, Nat.lcmUpto r < 2 * a → a ≤ Nat.lcmUpto r →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 2 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto r) ∧
        (∀ n ∈ B, n ≤ r * Erdos311DirectOracle.W r) ∧
        (∑ n ∈ B, (Nat.lcmUpto r : ℝ) / (n : ℝ)) = (a : ℝ) := by
  classical
  intro a hh aS
  let M : ℕ := Nat.lcmUpto r
  have hr1000 : 1000 ≤ r := by
    have hExp : (1000 : ℝ) ≤ Real.exp 1000 := by
      have h := Real.add_one_le_exp 1000
      linarith
    have hR : (1000 : ℝ) ≤ (r : ℝ) := le_trans hExp hr
    exact_mod_cast hR
  have hr3 : 3 ≤ r := by omega
  have hr6 : 6 ≤ r := by omega
  have hMpos : 0 < M := Nat.lcmUpto_pos r
  have hW3 : 3 ≤ Erdos311DirectOracle.W r :=
    Erdos311DirectOracle.W_ge_three hr
  have h6leH : 6 ≤ r * Erdos311DirectOracle.W r := by
    have h1000 : 1000 ≤ r := hr1000
    nlinarith
  rcases lt_or_eq_of_le aS with ha_lt | rfl
  · have hMltR : (M : ℝ) < 2 * (a : ℝ) := by exact_mod_cast hh
    have hslo : (Nat.lcmUpto r : ℝ) / 2 < (a : ℝ) := by linarith
    have hO : PoolOracle r (r * Erdos311DirectOracle.W r)
        (Erdos311DirectOracle.cost r) :=
      Erdos311DirectOracle.poolOracle_of_hStruct
        Erdos311Bridge.hStruct_from_UniformInterval hr
    have hcost : totalCost r (Erdos311DirectOracle.cost r) < 3 / 2 :=
      Erdos311DirectOracle.totalCost_lt_three_halves hr
    obtain ⟨B, hB2, hBdiv, hBle, hBsumNat⟩ :=
      poolOracle_assembly_target hO hcost hslo ha_lt
    have hBpos : ∀ n ∈ B, 0 < n := fun n hn => lt_of_lt_of_le (by norm_num) (hB2 n hn)
    have hBdivM : ∀ n ∈ B, n ∣ M := fun n hn => hBdiv n hn
    have hsumReal : (∑ n ∈ B, (M : ℝ) / (n : ℝ)) = (a : ℝ) := by
      have hcast : ((∑ n ∈ B, M / n : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast hBsumNat
      calc
        (∑ n ∈ B, (M : ℝ) / (n : ℝ))
            = ∑ n ∈ B, ((M / n : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl
              intro n hn
              have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hBpos n hn))
              exact (Nat.cast_div (hBdivM n hn) hnne).symm
        _ = ((∑ n ∈ B, M / n : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
        _ = (a : ℝ) := hcast
    exact ⟨B, hB2, hBdiv, hBle, hsumReal⟩
  · -- endpoint `a = M`: use `{2, 3, 6}`.
    let B : Finset ℕ := {2, 3, 6}
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have hsum : (∑ n ∈ B, (M : ℝ) / (n : ℝ)) = (M : ℝ) := by
      unfold B
      norm_num [Finset.sum_insert, Finset.mem_insert]
      ring
    have h2dvd : 2 ∣ M := by
      simpa [M] using lcmUpto_dvd_of_le (S := r) (k := 2) (by norm_num) (by omega)
    have h3dvd : 3 ∣ M := by
      simpa [M] using lcmUpto_dvd_of_le (S := r) (k := 3) (by norm_num) (by omega)
    have h6dvd : 6 ∣ M := by
      simpa [M] using lcmUpto_dvd_of_le (S := r) (k := 6) (by norm_num) hr6
    refine ⟨B, ?_, ?_, ?_, hsum⟩
    · intro n hn
      unfold B at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
    · intro n hn
      unfold B at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · exact h2dvd
      · exact h3dvd
      · exact h6dvd
    · intro n hn
      unfold B at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> omega

end Erdos311Bootstrap

namespace Erdos311ResiduePool

open Erdos311DirectOracle

/-- Cost function: `1` at `p = 2`, and `8 p^a / S` at odd `p`. -/
noncomputable def newCost (S : ℕ) (p a : ℕ) : ℝ :=
  if p = 2 then 1 else 8 * ((p : ℝ) ^ a) / (S : ℝ)

@[simp] lemma newCost_two (S a : ℕ) : newCost S 2 a = 1 := by
  simp [newCost]

@[simp] lemma newCost_odd {S p a : ℕ} (hp2 : p ≠ 2) :
    newCost S p a = 8 * ((p : ℝ) ^ a) / (S : ℝ) := by
  simp [newCost, hp2]

/-- Residue representation hypothesis at scale `D`: for every prime
`D < p <= S` and every residue `r`, there is a finset `K` of distinct
integers in `[1, D]` with inverse sum `r mod p` and reciprocal sum `<= 1`. -/
def ResiduePool (D S : ℕ) : Prop :=
  ∀ (p : ℕ) (r : ZMod p), p.Prime → D < p → p ≤ S →
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ D) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ 1

/-- Version of `scaled_pool_witness` with numerator bound `S * D` instead of
`S * W S`. -/
lemma scaled_pool_witness_D
    {S D p a M G dmax R : ℕ} {Dset : Finset ℕ} {r : ZMod p}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hGpow : ∃ g : ℕ, G = 2 ^ g)
    (hcap : Layer.IsCappedScale G dmax M)
    (hMleS : M ≤ S) (hMdiv : M ≤ (S * D) / p ^ a)
    (hDpos : ∀ d ∈ Dset, 1 ≤ d) (hDled : ∀ d ∈ Dset, d ≤ dmax)
    (hDfac : ∀ d ∈ Dset, d < p)
    (hDinv : (∑ d ∈ Dset, ((d : ZMod p)⁻¹)) = r * (G : ZMod p))
    (hDcost : (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) ≤ (R : ℝ)) :
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ S * D) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) / (G : ℝ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpApos : 0 < p ^ a := pow_pos hp.pos a
  rcases hGpow with ⟨g, hG_eq⟩
  subst G
  have hGpos : 0 < 2 ^ g := pow_pos (by norm_num) g
  let K : Finset ℕ := Dset.image (fun d : ℕ => 2 ^ g * d)
  have hinj : Set.InjOn (fun d : ℕ => 2 ^ g * d) (Dset : Set ℕ) := by
    intro x hx y hy hxy
    exact Nat.eq_of_mul_eq_mul_left hGpos hxy
  have hGz : ((2 ^ g : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 ^ g := (ZMod.natCast_eq_zero_iff (2 ^ g) p).mp hzero
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hdvd2
    omega
  have hDz : ∀ d ∈ Dset, ((d : ZMod p) ≠ 0) := by
    intro d hd hzero
    rw [ZMod.natCast_eq_zero_iff d p] at hzero
    have hdpos : 0 < d := by have := hDpos d hd; omega
    have hle := Nat.le_of_dvd hdpos hzero
    have hlt := hDfac d hd
    omega
  have hprops : ∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
      (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ S * D := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨d, hd, rfl⟩ := hk
    have hdpos : 0 < d := by have := hDpos d hd; omega
    have hGd_pos : 0 < 2 ^ g * d := Nat.mul_pos hGpos hdpos
    have hGd_le_M : 2 ^ g * d ≤ M := by
      calc
        2 ^ g * d ≤ 2 ^ g * dmax := Nat.mul_le_mul_left (2 ^ g) (hDled d hd)
        _ ≤ M := hcap.2.1
    have hGd_le_S : 2 ^ g * d ≤ S := le_trans hGd_le_M hMleS
    have hdiv := le_trans hGd_le_M hMdiv
    have hpa_mul := (Nat.le_div_iff_mul_le hpApos).mp hdiv
    have hpa_le : p ^ a * (2 ^ g * d) ≤ S * D := by
      calc
        p ^ a * (2 ^ g * d) = (2 ^ g * d) * p ^ a := Nat.mul_comm _ _
        _ ≤ S * D := hpa_mul
    have hfac : ∀ q : ℕ, q.Prime → q ∣ 2 ^ g * d → q < p := by
      intro q hq hqdiv
      rcases (hq.dvd_mul).mp hqdiv with hqG | hqd
      · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hqG
        have hqle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hq2
        omega
      · have hle := Nat.le_of_dvd hdpos hqd
        have hlt := hDfac d hd
        omega
    exact ⟨by omega, hGd_le_S, hfac, hpa_le⟩
  have hinv : (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r := by
    change (∑ k ∈ Dset.image (fun d : ℕ => 2 ^ g * d),
      ((k : ZMod p)⁻¹)) = r
    rw [Finset.sum_image hinj]
    calc
      (∑ d ∈ Dset, ((((2 ^ g * d : ℕ)) : ZMod p)⁻¹))
          = ∑ d ∈ Dset, (((2 ^ g : ℕ) : ZMod p)⁻¹ * ((d : ZMod p)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Nat.cast_mul, mul_inv]
      _ = ∑ d ∈ Dset, ((d : ZMod p)⁻¹ * (((2 ^ g : ℕ) : ZMod p)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [mul_comm]
      _ = (∑ d ∈ Dset, ((d : ZMod p)⁻¹)) * (((2 ^ g : ℕ) : ZMod p)⁻¹) := by
            rw [Finset.sum_mul]
      _ = (r * ((2 ^ g : ℕ) : ZMod p)) * (((2 ^ g : ℕ) : ZMod p)⁻¹) := by
            rw [hDinv]
      _ = r := by
            rw [mul_assoc, mul_inv_cancel₀ hGz, mul_one]
  have hcost : (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) / (2 ^ g : ℕ) := by
    have h2gR : (((2 ^ g : ℕ) : ℝ)) = (2 : ℝ) ^ g := by
      rw [Nat.cast_pow]
      norm_num
    rw [h2gR]
    change (∑ k ∈ Dset.image (fun d : ℕ => 2 ^ g * d),
      (1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) / (2 : ℝ) ^ g
    rw [Finset.sum_image hinj]
    have hterm : ∀ d ∈ Dset,
        (1 : ℝ) / (((2 ^ g * d : ℕ) : ℝ)) =
          (1 / (2 : ℝ) ^ g) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      rw [Nat.cast_mul, h2gR]
      have hdRpos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 0 < d by have := hDpos d hd; omega)
      have h2gpos : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
      field_simp [ne_of_gt h2gpos, ne_of_gt hdRpos]
    calc
      (∑ d ∈ Dset, (1 : ℝ) / (((2 ^ g * d : ℕ) : ℝ)))
          = ∑ d ∈ Dset, (1 / (2 : ℝ) ^ g) * ((1 : ℝ) / (d : ℝ)) :=
              Finset.sum_congr rfl hterm
      _ = (1 / (2 : ℝ) ^ g) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by
              rw [Finset.mul_sum]
      _ ≤ (1 / (2 : ℝ) ^ g) * (R : ℝ) := by
              apply mul_le_mul_of_nonneg_left hDcost
              positivity
      _ = (R : ℝ) / (2 : ℝ) ^ g := by field_simp
  exact ⟨K, by simpa [K] using hprops, hinv, hcost⟩


/-- Construct the global `PoolOracle` for `N = S * D` from the scale-`D`
residue hypothesis. -/
theorem poolOracle_of_residuePool {S D : ℕ}
    (hRes : ResiduePool D S)
    (hS : Real.exp 1000 ≤ (S : ℝ))
    (hDpos : 0 < D) (hDleS : D ≤ S) :
    Erdos311AssemblyGlobal.PoolOracle S (S * D) (newCost S) := by
  intro p a hp ha1 ha2 r
  have hSposR : (0 : ℝ) < (S : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := by exact_mod_cast hSposR
  have hD1 : 1 ≤ D := hDpos
  by_cases hp2 : p = 2
  · subst p
    have hval : r.val = 0 ∨ r.val = 1 := by
      have hv := ZMod.val_lt r
      omega
    rcases hval with hr0 | hr1
    · have hr : r = 0 := by
        rw [← ZMod.natCast_zmod_val r, hr0]
        norm_num
      refine ⟨∅, ?_, ?_, ?_⟩
      · intro k hk
        simp at hk
      · simp [hr]
      · simp [newCost_two]
    · have hr : r = 1 := by
        rw [← ZMod.natCast_zmod_val r, hr1]
        norm_num
      refine ⟨{1}, ?_, ?_, ?_⟩
      · intro k hk
        rw [Finset.mem_singleton] at hk
        subst k
        have hp2S : 2 ^ a ≤ S := by
          have h1 : 2 ^ a ≤ 2 ^ (Nat.log 2 S) :=
            pow_le_pow_right' (by norm_num : 1 ≤ 2) ha2
          have h2 : 2 ^ (Nat.log 2 S) ≤ S :=
            Nat.pow_log_le_self 2 (Nat.ne_of_gt hSpos)
          exact le_trans h1 h2
        refine ⟨le_rfl, by omega, ?_, ?_⟩
        · intro q hq hqdiv
          have hqle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 1) hqdiv
          have hqgt : 1 < q := hq.one_lt
          omega
        · calc
            2 ^ a * 1 = 2 ^ a := Nat.mul_one _
            _ ≤ S := hp2S
            _ = S * 1 := (Nat.mul_one S).symm
            _ ≤ S * D := Nat.mul_le_mul_left S hD1
      · rw [Finset.sum_singleton]
        simp [hr]
      · simp [newCost_two]
  · have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := hp.two_le
      omega
    have hpApos : 0 < p ^ a := pow_pos hp.pos a
    have hpA_le_S : p ^ a ≤ S := by
      have h1 : p ^ a ≤ p ^ (p.log S) :=
        pow_le_pow_right' (by omega : 1 ≤ p) ha2
      have h2 : p ^ (p.log S) ≤ S :=
        Nat.pow_log_le_self p (Nat.ne_of_gt hSpos)
      exact le_trans h1 h2
    have hpS : p ≤ S := by
      have h1 : p ^ (1 : ℕ) ≤ p ^ a :=
        pow_le_pow_right' (by omega : 1 ≤ p) ha1
      have h2 : p ≤ p ^ a := by simpa using h1
      exact le_trans h2 hpA_le_S
    by_cases hpD : p ≤ D
    · -- small-prime branch: powers of two, bounded by `dmax = pow2Q p ≤ p`
      let dmax : ℕ := pow2Q p
      have hdmax_pos : 0 < dmax := pow2Q_pos p
      have hdmax_lt_p : dmax < p := pow2Q_lt_self hp hp3
      have hdmax_le_p : dmax ≤ p := le_of_lt hdmax_lt_p
      have hdmax_le_D : dmax ≤ D := le_trans hdmax_le_p hpD
      have hdmax_le_S : dmax ≤ S := le_trans hdmax_le_D hDleS
      have hdmax_le_M : dmax ≤ min ((S * D) / p ^ a) S := by
        apply le_min
        · rw [Nat.le_div_iff_mul_le hpApos]
          calc
            dmax * p ^ a ≤ D * p ^ a := Nat.mul_le_mul_right (p ^ a) hdmax_le_D
            _ = p ^ a * D := Nat.mul_comm _ _
            _ ≤ S * D := Nat.mul_le_mul_right D hpA_le_S
        · exact hdmax_le_S
      obtain ⟨g, hcap⟩ := Layer.exists_pow_two_cappedScale
        (min ((S * D) / p ^ a) S) dmax hdmax_pos hdmax_le_M
      let G : ℕ := 2 ^ g
      have hGpow : ∃ j : ℕ, G = 2 ^ j := ⟨g, rfl⟩
      have hGpos : 0 < G := hcap.1
      let rG : ZMod p := r * (G : ZMod p)
      obtain ⟨Dset, hDmem, hDinvD, hDcostD⟩ := pow2_pool_covers p hp hp3 rG
      have hDmempos : ∀ d ∈ Dset, 1 ≤ d := by
        intro d hd
        have hmem := hDmem d hd
        rw [mem_pow2Pool] at hmem
        obtain ⟨b, hb, rfl⟩ := hmem
        have hpowpos : 0 < 2 ^ b := pow_pos (by norm_num) b
        omega
      have hDled : ∀ d ∈ Dset, d ≤ dmax := by
        intro d hd
        have hdvd := pow2Q_dvd_pool (hDmem d hd)
        exact Nat.le_of_dvd hdmax_pos hdvd
      have hDfac : ∀ d ∈ Dset, d < p := by
        intro d hd
        exact lt_of_le_of_lt (hDled d hd) hdmax_lt_p
      obtain ⟨K, hKprops, hKinv, hKcost⟩ := scaled_pool_witness_D
        (S := S) (D := D) (p := p) (a := a)
        (M := min ((S * D) / p ^ a) S)
        (G := G) (dmax := dmax) (R := 2) (Dset := Dset) (r := r)
        hp hp3 hGpow hcap (min_le_right _ _) (min_le_left _ _)
        hDmempos hDled hDfac hDinvD hDcostD
      refine ⟨K, hKprops, hKinv, ?_⟩
      rw [newCost_odd (S := S) (p := p) (a := a) hp2]
      have hKcost' : (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ (2 : ℝ) / (G : ℝ) := by
        simpa using hKcost
      by_cases hpaD : p ^ a ≤ D
      · -- low sub-branch: layer_cost_low
        have hlayer := Layer.layer_cost_low (R := (2 : ℝ)) (S := S) (W := D)
          (pA := p ^ a) (dmax := dmax) (G := G)
          (by norm_num) hSpos hpApos hdmax_pos hpaD hcap
        have hpAposR : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hpApos
        have hmul := mul_le_mul_of_nonneg_left hlayer hpAposR.le
        have hleft : ((p ^ a : ℕ) : ℝ) * ((2 : ℝ) / (((p ^ a : ℕ) : ℝ) * (G : ℝ)))
            = (2 : ℝ) / (G : ℝ) := by
          field_simp [hpAposR.ne']
        have hright : ((p ^ a : ℕ) : ℝ) *
            (2 * (2 : ℝ) * (dmax : ℝ) / (((p ^ a : ℕ) : ℝ) * (S : ℝ)))
            = 4 * (dmax : ℝ) / (S : ℝ) := by
          field_simp [hpAposR.ne', hSposR.ne']
          ring
        have h2G : (2 : ℝ) / (G : ℝ) ≤ 4 * (dmax : ℝ) / (S : ℝ) := by
          rw [← hleft, ← hright]
          exact hmul
        have hdmax_le_SR : (dmax : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdmax_le_p
        have hp_le_pa : (p : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by
          have hnat : p ≤ p ^ a := by
            have h := pow_le_pow_right' (by omega : 1 ≤ p) ha1
            simpa using h
          exact_mod_cast hnat
        have hcastpa : ((p ^ a : ℕ) : ℝ) = (p : ℝ) ^ a := by rw [Nat.cast_pow]
        have hstep : 4 * (dmax : ℝ) / (S : ℝ) ≤ 8 * ((p : ℝ) ^ a) / (S : ℝ) := by
          have hnum : 4 * (dmax : ℝ) ≤ 8 * ((p : ℝ) ^ a) := by
            rw [← hcastpa]
            nlinarith [hdmax_le_SR, hp_le_pa]
          have hposS : (0 : ℝ) < (S : ℝ) := hSposR
          exact div_le_div_of_nonneg_right hnum hposS.le
        exact hKcost'.trans (h2G.trans hstep)
      · -- high sub-branch: layer_cost_high
        have hWlt : D < p ^ a := Nat.lt_of_not_ge hpaD
        have hlayer := Layer.layer_cost_high (R := (2 : ℝ)) (S := S) (W := D)
          (pA := p ^ a) (dmax := dmax) (G := G)
          (by norm_num) hSpos hDpos hpApos hdmax_pos hWlt hpA_le_S hcap
        have hpAposR : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hpApos
        have hmul := mul_le_mul_of_nonneg_left hlayer hpAposR.le
        have hleft : ((p ^ a : ℕ) : ℝ) * ((2 : ℝ) / (((p ^ a : ℕ) : ℝ) * (G : ℝ)))
            = (2 : ℝ) / (G : ℝ) := by
          field_simp [hpAposR.ne']
        have h2G : (2 : ℝ) / (G : ℝ) ≤
            ((p ^ a : ℕ) : ℝ) * (4 * (2 : ℝ) * (dmax : ℝ) / ((S : ℝ) * (D : ℝ))) := by
          rw [← hleft]
          exact hmul
        have hdmax_le_DR : (dmax : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdmax_le_D
        have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
        have hstep1 : 4 * (2 : ℝ) * (dmax : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ 8 / (S : ℝ) := by
          have hden : (0 : ℝ) < (S : ℝ) * (D : ℝ) := mul_pos hSposR hDposR
          rw [div_le_div_iff₀ hden hSposR]
          have : 8 * (dmax : ℝ) * (S : ℝ) ≤ 8 * (S : ℝ) * (D : ℝ) := by
            nlinarith [hdmax_le_DR, hSposR]
          nlinarith
        have hstep2 : ((p ^ a : ℕ) : ℝ) * (8 / (S : ℝ)) =
            8 * ((p : ℝ) ^ a) / (S : ℝ) := by
          rw [Nat.cast_pow]
          field_simp [hSposR.ne']
        have hmain : (2 : ℝ) / (G : ℝ) ≤ 8 * ((p : ℝ) ^ a) / (S : ℝ) := by
          calc
            (2 : ℝ) / (G : ℝ)
                ≤ ((p ^ a : ℕ) : ℝ) * (4 * (2 : ℝ) * (dmax : ℝ) / ((S : ℝ) * (D : ℝ))) := h2G
            _ ≤ ((p ^ a : ℕ) : ℝ) * (8 / (S : ℝ)) := by
                apply mul_le_mul_of_nonneg_left hstep1 (by positivity)
            _ = 8 * ((p : ℝ) ^ a) / (S : ℝ) := hstep2
        exact hKcost'.trans hmain
    · -- large-prime branch: use ResiduePool
      have hpDlt : D < p := Nat.lt_of_not_ge hpD
      let dmax : ℕ := D
      have hdmax_pos : 0 < dmax := hDpos
      have hdmax_le_M : dmax ≤ min ((S * D) / p ^ a) S := by
        apply le_min
        · rw [Nat.le_div_iff_mul_le hpApos]
          calc
            D * p ^ a = p ^ a * D := Nat.mul_comm _ _
            _ ≤ S * D := Nat.mul_le_mul_right D hpA_le_S
        · exact hDleS
      obtain ⟨g, hcap⟩ := Layer.exists_pow_two_cappedScale
        (min ((S * D) / p ^ a) S) dmax hdmax_pos hdmax_le_M
      let G : ℕ := 2 ^ g
      have hGpow : ∃ j : ℕ, G = 2 ^ j := ⟨g, rfl⟩
      have hGpos : 0 < G := hcap.1
      let rG : ZMod p := r * (G : ZMod p)
      obtain ⟨Dset, hDbox, hDinvD, hDcostD⟩ := hRes p rG hp hpDlt hpS
      have hDmempos : ∀ d ∈ Dset, 1 ≤ d := fun d hd => (hDbox d hd).1
      have hDled : ∀ d ∈ Dset, d ≤ dmax := fun d hd => (hDbox d hd).2
      have hDfac : ∀ d ∈ Dset, d < p := by
        intro d hd
        exact lt_of_le_of_lt (hDled d hd) hpDlt
      obtain ⟨K, hKprops, hKinv, hKcost⟩ := scaled_pool_witness_D
        (S := S) (D := D) (p := p) (a := a)
        (M := min ((S * D) / p ^ a) S)
        (G := G) (dmax := dmax) (R := 1) (Dset := Dset) (r := r)
        hp hp3 hGpow hcap (min_le_right _ _) (min_le_left _ _)
        hDmempos hDled hDfac hDinvD (by simpa using hDcostD)
      refine ⟨K, hKprops, hKinv, ?_⟩
      rw [newCost_odd (S := S) (p := p) (a := a) hp2]
      have hKcost' : (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ (1 : ℝ) / (G : ℝ) := by
        simpa using hKcost
      have hpa_gt : D < p ^ a := by
        have h1 : p ^ (1 : ℕ) ≤ p ^ a :=
          pow_le_pow_right' (by omega : 1 ≤ p) ha1
        have h2 : p ≤ p ^ a := by simpa using h1
        exact lt_of_lt_of_le hpDlt h2
      have hlayer := Layer.layer_cost_high (R := (1 : ℝ)) (S := S) (W := D)
        (pA := p ^ a) (dmax := dmax) (G := G)
        (by norm_num) hSpos hDpos hpApos hdmax_pos hpa_gt hpA_le_S hcap
      have hpAposR : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hpApos
      have hmul := mul_le_mul_of_nonneg_left hlayer hpAposR.le
      have hleft : ((p ^ a : ℕ) : ℝ) * ((1 : ℝ) / (((p ^ a : ℕ) : ℝ) * (G : ℝ)))
          = (1 : ℝ) / (G : ℝ) := by
        field_simp [hpAposR.ne']
      have hright : ((p ^ a : ℕ) : ℝ) *
          (4 * (1 : ℝ) * (D : ℝ) / ((S : ℝ) * (D : ℝ)))
          = 4 / (S : ℝ) * ((p ^ a : ℕ) : ℝ) := by
        have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDpos)
        field_simp [hSposR.ne', hDne]
      have h1G : (1 : ℝ) / (G : ℝ) ≤ 4 / (S : ℝ) * ((p ^ a : ℕ) : ℝ) := by
        rw [← hleft, ← hright]
        exact hmul
      have hstepra : 4 / (S : ℝ) * ((p ^ a : ℕ) : ℝ) ≤
          8 * ((p : ℝ) ^ a) / (S : ℝ) := by
        rw [Nat.cast_pow]
        have hposS : (0 : ℝ) < (S : ℝ) := hSposR
        have hpw : (0 : ℝ) ≤ (p : ℝ) ^ a := by positivity
        calc
          4 / (S : ℝ) * (p : ℝ) ^ a = 4 * (p : ℝ) ^ a / (S : ℝ) := by ring
          _ ≤ 8 * (p : ℝ) ^ a / (S : ℝ) := by
              apply div_le_div_of_nonneg_right _ hposS.le
              nlinarith [hpw]
      exact hKcost'.trans (h1G.trans hstepra)

/-!
# Total-cost bound for a pool of size `D`

This file isolates the cost estimate needed for the plan improving Erdős 311 to
`exp(-c N / (log N (log log N)^4))`.  For a pool whose cofactors are bounded by
`D` (instead of `W S ~ (log S)^2`), we define the oracle cost function
`costD D S p a` and prove, assuming `D^2 ≤ S` and `S ≥ exp 1000`, that the total
weighted cost over all prime powers is `< 3/2`.

The proof is elementary and follows the cost decomposition of the existing
`(log N)^2` base proof (`Solution/Base.lean`), with `D` in place of `W S` and the
large-prime branch costing `4 p^a / S` rather than `16 p^a / S`.
-/

open scoped BigOperators

set_option maxHeartbeats 1000000

namespace Erdos311NewCost

/-- Concrete cost function for pool scale `D`.  For `p = 2` it costs 1.
For odd `p < D` it uses the powers-of-two pool; for `p >= D` it uses the new
pool (reciprocal cost at most 1 after scaling). -/
noncomputable def costD (D S : ℕ) : ℕ → ℕ → ℝ :=
  fun p a =>
    if p = 2 then 1
    else if p < D then
      if p ^ a ≤ D then 4 * (p : ℝ) / (S : ℝ)
      else 8 * (p : ℝ) * ((p : ℝ) ^ a) / ((S : ℝ) * (D : ℝ))
    else 4 * ((p : ℝ) ^ a) / (S : ℝ)

@[simp] lemma costD_two (D S a : ℕ) : costD D S 2 a = 1 := by
  simp [costD]

@[simp] lemma costD_odd_low {D S p a : ℕ} (hp2 : p ≠ 2) (hpD : p < D)
    (hpa : p ^ a ≤ D) : costD D S p a = 4 * (p : ℝ) / (S : ℝ) := by
  simp [costD, hp2, hpD, hpa]

@[simp] lemma costD_odd_high {D S p a : ℕ} (hp2 : p ≠ 2) (hpD : p < D)
    (hpa : ¬ p ^ a ≤ D) :
    costD D S p a = 8 * (p : ℝ) * ((p : ℝ) ^ a) / ((S : ℝ) * (D : ℝ)) := by
  simp [costD, hp2, hpD, hpa]

@[simp] lemma costD_large {D S p a : ℕ} (hp2 : p ≠ 2) (hpD : ¬ p < D) :
    costD D S p a = 4 * ((p : ℝ) ^ a) / (S : ℝ) := by
  simp [costD, hp2, hpD]

/-- Per-prime weighted cost. -/
noncomputable def primeCost (S : ℕ) (c : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (p.log S), (1 : ℝ) / (p : ℝ) ^ a * c p a

/-- Total weighted cost over all primes `≤ S`. -/
noncomputable def totalCost (S : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE S, primeCost S c p

lemma sum_Icc_one_eq_sum_range (e : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 e, f a) =
      ∑ a ∈ Finset.range e, f (a + 1) := by
  have hset : Finset.Icc 1 e = (Finset.range e).image (fun a => a + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ha
      exact ⟨a - 1, by omega, by omega⟩
    · rintro ⟨b, hb, rfl⟩
      omega
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  change x + 1 = y + 1 at hxy
  omega

lemma sum_inv_pow_le_inv_sub_one (p : ℕ) (hp : 1 < p) (e : ℕ) :
    (∑ a ∈ Finset.range e, (1 : ℝ) / (p : ℝ) ^ (a + 1)) ≤
      1 / ((p : ℝ) - 1) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcongr :
      (∑ a ∈ Finset.range e, (1 : ℝ) / (p : ℝ) ^ (a + 1)) =
      ∑ a ∈ Finset.range e,
        ((1 : ℝ) / (p : ℝ) ^ a - 1 / (p : ℝ) ^ (a + 1)) /
          ((p : ℝ) - 1) := by
    apply Finset.sum_congr rfl
    intro a _
    have hpa : (p : ℝ) ^ (a + 1) = (p : ℝ) * (p : ℝ) ^ a := by ring
    field_simp [hp0, hden, pow_ne_zero (a + 1) hp0, pow_ne_zero a hp0]
    rw [hpa]
    ring
  rw [hcongr, ← Finset.sum_div]
  have hsub := Finset.sum_range_sub' (fun a => (1 : ℝ) / (p : ℝ) ^ a) e
  rw [hsub]
  rw [div_le_div_iff₀ hden hden]
  have hpos : (0 : ℝ) ≤ 1 / (p : ℝ) ^ e := by positivity
  simp only [pow_zero, div_one]
  nlinarith

lemma sum_inv_pow_le_inv_sub_one_of_subset (p : ℕ) (hp : 1 < p) {e : ℕ}
    {L : Finset ℕ} (hL : L ⊆ Finset.range e) :
    (∑ a ∈ L, (1 : ℝ) / (p : ℝ) ^ (a + 1)) ≤
      1 / ((p : ℝ) - 1) := by
  calc
    (∑ a ∈ L, (1 : ℝ) / (p : ℝ) ^ (a + 1))
        ≤ ∑ a ∈ Finset.range e, (1 : ℝ) / (p : ℝ) ^ (a + 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hL
          intro a _ _
          positivity
    _ ≤ 1 / ((p : ℝ) - 1) := sum_inv_pow_le_inv_sub_one p hp e

lemma log2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  nlinarith

lemma log_bound_of_pow_le {S p e : ℕ} (hp2 : 2 ≤ p) (hS : 0 < S)
    (hpow : p ^ e ≤ S) :
    (e : ℝ) ≤ 2 * Real.log (S : ℝ) := by
  have hpS_nat : 2 ^ e ≤ S := le_trans (pow_le_pow_left' hp2 e) hpow
  have hpS : ((2 : ℝ) ^ e) ≤ (S : ℝ) := by
    have hcast := hpS_nat
    exact_mod_cast hcast
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlog := Real.log_le_log h2pos hpS
  have hlogpow : Real.log ((2 : ℝ) ^ e) = (e : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hbound : (e : ℝ) * Real.log 2 ≤ Real.log (S : ℝ) := by
    simpa [hlogpow] using hlog
  have hnonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hhalf := log2_ge_half
  nlinarith

lemma primeCost_two_le (D S : ℕ) : primeCost S (costD D S) 2 ≤ 1 := by
  unfold primeCost
  rw [sum_Icc_one_eq_sum_range]
  have hsum_eq :
      (∑ a ∈ Finset.range (Nat.log 2 S),
          (1 : ℝ) / ((2 : ℕ) : ℝ) ^ (a + 1) * costD D S 2 (a + 1)) =
      ∑ a ∈ Finset.range (Nat.log 2 S),
          (1 : ℝ) / ((2 : ℕ) : ℝ) ^ (a + 1) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [costD_two]
    ring
  rw [hsum_eq]
  have hgeom := sum_inv_pow_le_inv_sub_one 2 (by norm_num) (Nat.log 2 S)
  have hgeom1 : (∑ x ∈ Finset.range (Nat.log 2 S),
      (1 : ℝ) / (2 : ℝ) ^ (x + 1)) ≤ 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hgeom
  simpa using hgeom1

lemma primeCost_small_eq {D S p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpD : p < D) (hS : 0 < S) (hD : 0 < D) :
    primeCost S (costD D S) p ≤
      4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
        (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := by
  let f : ℕ → ℝ := fun a => (1 : ℝ) / (p : ℝ) ^ a * costD D S p a
  let e : ℕ := p.log S
  let Lset : Finset ℕ :=
    (Finset.range e).filter (fun a => p ^ (a + 1) ≤ D)
  let Hset : Finset ℕ :=
    (Finset.range e).filter (fun a => ¬ p ^ (a + 1) ≤ D)
  have hshift : primeCost S (costD D S) p =
      ∑ a ∈ Finset.range e, f (a + 1) := by
    unfold primeCost
    rw [sum_Icc_one_eq_sum_range]
  have hsplit : (∑ a ∈ Finset.range e, f (a + 1)) =
      (∑ a ∈ Lset, f (a + 1)) + (∑ a ∈ Hset, f (a + 1)) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range e)
      (fun a => p ^ (a + 1) ≤ D) (fun a => f (a + 1))
    exact h.symm
  have hlow : (∑ a ∈ Lset, f (a + 1)) ≤
      4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
    have hcost : ∀ a ∈ Lset, f (a + 1) ≤
        (4 * (p : ℝ) / (S : ℝ)) * (1 / (p : ℝ) ^ (a + 1)) := by
      intro a ha
      have hpaD := (Finset.mem_filter.mp ha).2
      have hterm : costD D S p (a + 1) = 4 * (p : ℝ) / (S : ℝ) :=
        costD_odd_low hp2 hpD hpaD
      simp only [f, hterm]
      rw [mul_comm]
    have hsumle := Finset.sum_le_sum hcost
    have hgeom := sum_inv_pow_le_inv_sub_one_of_subset p hp.one_lt
      (show Lset ⊆ Finset.range e from Finset.filter_subset _ _)
    have hcoef : (0 : ℝ) ≤ 4 * (p : ℝ) / (S : ℝ) := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      positivity
    have hmul := mul_le_mul_of_nonneg_left hgeom hcoef
    calc
      (∑ a ∈ Lset, f (a + 1))
          ≤ (∑ a ∈ Lset, (4 * (p : ℝ) / (S : ℝ)) *
              (1 / (p : ℝ) ^ (a + 1))) := hsumle
      _ = (4 * (p : ℝ) / (S : ℝ)) *
            (∑ a ∈ Lset, 1 / (p : ℝ) ^ (a + 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (4 * (p : ℝ) / (S : ℝ)) * (1 / ((p : ℝ) - 1)) := hmul
      _ = 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
          have hden : (p : ℝ) - 1 ≠ 0 := by nlinarith
          field_simp [hSposR.ne', hden]
  have hhigh : (∑ a ∈ Hset, f (a + 1)) ≤
      (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := by
    have hcost : ∀ a ∈ Hset, f (a + 1) ≤
        8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)) := by
      intro a ha
      have hnot := (Finset.mem_filter.mp ha).2
      have hterm : costD D S p (a + 1) =
          8 * (p : ℝ) * ((p : ℝ) ^ (a + 1)) /
            ((S : ℝ) * (D : ℝ)) :=
        costD_odd_high hp2 hpD hnot
      simp only [f, hterm]
      have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ hpR0
      have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
      have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      have heq : (1 : ℝ) / (p : ℝ) ^ (a + 1) *
          (8 * (p : ℝ) * ((p : ℝ) ^ (a + 1)) / ((S : ℝ) * (D : ℝ))) =
          8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)) := by
        field_simp [hpw, hSne, hDne]
      exact le_of_eq heq
    have hsumle := Finset.sum_le_sum hcost
    have hconst : (∑ _a ∈ Hset, 8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) =
        (Hset.card : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcardNat : Hset.card ≤ p.log S := by
      simpa [e, Hset] using Finset.card_filter_le (Finset.range e)
        (fun a => ¬ p ^ (a + 1) ≤ D)
    have hcard : (Hset.card : ℝ) ≤ (p.log S : ℝ) := by exact_mod_cast hcardNat
    have hC : (0 : ℝ) ≤ 8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)) := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      positivity
    have hmul := mul_le_mul_of_nonneg_right hcard hC
    calc
      (∑ a ∈ Hset, f (a + 1))
          ≤ (∑ _a ∈ Hset, 8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := hsumle
      _ = (Hset.card : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := hconst
      _ ≤ (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := hmul
  calc
    primeCost S (costD D S) p = ∑ a ∈ Finset.range e, f (a + 1) := hshift
    _ = (∑ a ∈ Lset, f (a + 1)) + (∑ a ∈ Hset, f (a + 1)) := hsplit
    _ ≤ 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
          (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) :=
        add_le_add hlow hhigh

lemma small_primeCost_pointwise {D S p : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ))
    (hD : 3 ≤ D) (hp : p.Prime) (hp2 : p ≠ 2) (hpD : p < D) :
    primeCost S (costD D S) p ≤
      6 / (S : ℝ) + 16 * Real.log (S : ℝ) / (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := by
    have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
    have hlog := Real.log_le_log (Real.exp_pos 1000) hS
    rw [Real.log_exp] at hlog
    simpa [L] using hlog
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hDpos : 0 < D := by omega
  have hbase := primeCost_small_eq hp hp2 hpD hSpos hDpos
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hterm1 : 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) ≤ 6 / (S : ℝ) := by
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (mul_pos hSposR hpden) hSposR]
    nlinarith
  have he_le : (p.log S : ℝ) ≤ 2 * L := by
    have hpow : p ^ (p.log S) ≤ S :=
      Nat.pow_log_le_self p (Nat.ne_of_gt hSpos)
    have hbound := log_bound_of_pow_le hp.two_le hSpos hpow
    simpa [L] using hbound
  have hpDle : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_of_lt hpD)
  have hcoef_le : 8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)) ≤ 8 / (S : ℝ) := by
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    rw [div_le_div_iff₀ (mul_pos hSposR hDposR) hSposR]
    have hmul : (p : ℝ) * (S : ℝ) ≤ (D : ℝ) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hpDle hSposR.le
    nlinarith
  have hcoef_nonneg : (0 : ℝ) ≤ 8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have he_nonneg : (0 : ℝ) ≤ (p.log S : ℝ) := Nat.cast_nonneg _
  have hterm2 : (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) ≤
      16 * L / (S : ℝ) := by
    have hmul := mul_le_mul he_le hcoef_le hcoef_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)
    calc
      (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ)))
          ≤ (2 * L) * (8 / (S : ℝ)) := hmul
      _ = 16 * L / (S : ℝ) := by ring
  calc
    primeCost S (costD D S) p
        ≤ 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
            (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (D : ℝ))) := hbase
    _ ≤ 6 / (S : ℝ) + 16 * L / (S : ℝ) := add_le_add hterm1 hterm2
    _ = 6 / (S : ℝ) + 16 * Real.log (S : ℝ) / (S : ℝ) := by rfl

lemma primeCost_large_eq {D S p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpD : ¬ p < D) (hS : 0 < S) :
    primeCost S (costD D S) p = 4 * (p.log S : ℝ) / (S : ℝ) := by
  unfold primeCost
  rw [sum_Icc_one_eq_sum_range]
  have hterm : ∀ a : ℕ,
      (1 : ℝ) / (p : ℝ) ^ (a + 1) * costD D S p (a + 1) = 4 / (S : ℝ) := by
    intro a
    rw [costD_large hp2 hpD]
    have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ hpR0
    have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    field_simp [hpw, hSne]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Bound on `∑ log_p S` over all primes `p ≤ S`. -/
lemma sum_log_p_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (∑ p ∈ Nat.primesLE S, (p.log S : ℝ))
      ≤ 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * Real.log (S : ℝ) * Real.sqrt (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := by
    have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
    have hlog := Real.log_le_log (Real.exp_pos 1000) hS
    rw [Real.log_exp] at hlog
    simpa [L] using hlog
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  let Pbig : Finset ℕ := Nat.primesLE S
  let Plarge : Finset ℕ := Pbig.filter (fun p => S < p ^ 2)
  let Pmid : Finset ℕ := Pbig.filter (fun p => ¬ S < p ^ 2)
  have hsplit : (∑ p ∈ Pbig, (p.log S : ℝ)) =
      (∑ p ∈ Plarge, (p.log S : ℝ)) + (∑ p ∈ Pmid, (p.log S : ℝ)) := by
    have h := Finset.sum_filter_add_sum_filter_not Pbig (fun p => S < p ^ 2)
      (fun p => (p.log S : ℝ))
    exact h.symm
  have hlarge_terms : ∀ p ∈ Plarge, (p.log S : ℝ) = 1 := by
    intro p hp
    have hpbig := (Finset.mem_filter.mp hp).1
    have hlarge : S < p ^ 2 := (Finset.mem_filter.mp hp).2
    have hpP := ((Nat.mem_primesLE).mp hpbig)
    have hpprime : p.Prime := hpP.2
    have hlow : p ^ (p.log S) ≤ S :=
      Nat.pow_log_le_self p (Nat.ne_of_gt hSpos)
    have hhigh : S < p ^ (p.log S + 1) := by
      have h := Nat.lt_pow_succ_log_self (b := p) hpprime.one_lt S
      simpa using h
    have h1 : p.log S = 1 := by
      by_contra hne
      have hcases : p.log S = 0 ∨ 2 ≤ p.log S := by omega
      rcases hcases with h0 | h2
      · rw [h0] at hhigh
        simp at hhigh
        omega
      · have hpow2 : p ^ 2 ≤ p ^ (p.log S) :=
          pow_le_pow_right' hpprime.one_lt.le h2
        have hle := le_trans hpow2 hlow
        omega
    rw [h1]
    norm_num
  have hlarge_sum : (∑ p ∈ Plarge, (p.log S : ℝ)) = (Plarge.card : ℝ) := by
    rw [Finset.sum_congr rfl hlarge_terms]
    rw [Finset.sum_const, nsmul_eq_mul]
    simp
  have hlarge_bound : (∑ p ∈ Plarge, (p.log S : ℝ)) ≤
      2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) := by
    rw [hlarge_sum]
    -- Chebyshev theta bound applied to the primes in Plarge, each > sqrt S
    let Q : Finset ℕ := Plarge
    have hQsub : Q ⊆ Nat.primesLE S := Finset.filter_subset _ _
    have hterm : ∀ p ∈ Q, L / 2 ≤ Real.log (p : ℝ) := by
      intro p hp
      have hpP := ((Nat.mem_primesLE).mp (hQsub hp)).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hsq_nat : S < p ^ 2 := (Finset.mem_filter.mp hp).2
      have hsq : (S : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hsq_nat
      have hlog := Real.log_lt_log hSposR hsq
      have hlog2 : Real.log ((p : ℝ) ^ 2) = 2 * Real.log (p : ℝ) := by
        rw [Real.log_pow]
        norm_num
      rw [hlog2] at hlog
      have hLdef : Real.log (S : ℝ) = L := rfl
      rw [hLdef] at hlog
      linarith
    have hsum_ge : (∑ p ∈ Q, L / 2) ≤
        ∑ p ∈ Q, Real.log (p : ℝ) :=
      Finset.sum_le_sum hterm
    have hsum_le_all : (∑ p ∈ Q, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQsub
      intro p hpP _
      have hpprime : p.Prime := ((Nat.mem_primesLE).mp hpP).2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have h2 : 2 ≤ p := hpprime.two_le
        exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) h2)
      exact Real.log_nonneg hp1
    have htheta : (∑ p ∈ Nat.primesLE S, Real.log (p : ℝ)) ≤
        Real.log 4 * (S : ℝ) := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log S]
      exact Chebyshev.theta_le_log4_mul_x hSposR.le
    have hleft : (∑ p ∈ Q, L / 2) = (Q.card : ℝ) * (L / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hLpos : (0 : ℝ) < L := by linarith
    have hbound : (Q.card : ℝ) * (L / 2) ≤ Real.log 4 * (S : ℝ) := by
      calc
        (Q.card : ℝ) * (L / 2) = ∑ p ∈ Q, L / 2 := hleft.symm
        _ ≤ ∑ p ∈ Q, Real.log (p : ℝ) := hsum_ge
        _ ≤ ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) := hsum_le_all
        _ ≤ Real.log 4 * (S : ℝ) := htheta
    show (Q.card : ℝ) ≤ 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ)
    have hLdef : Real.log (S : ℝ) = L := rfl
    rw [hLdef, le_div_iff₀ hLpos]
    nlinarith
  have hmid_terms : ∀ p ∈ Pmid, (p.log S : ℝ) ≤ 2 * L := by
    intro p hp
    have hpbig := (Finset.mem_filter.mp hp).1
    have hnot : ¬ S < p ^ 2 := (Finset.mem_filter.mp hp).2
    have hsq : p ^ 2 ≤ S := by omega
    have hpP := ((Nat.mem_primesLE).mp hpbig)
    have hpprime : p.Prime := hpP.2
    have hpow : p ^ (p.log S) ≤ S :=
      Nat.pow_log_le_self p (Nat.ne_of_gt hSpos)
    have hbound := log_bound_of_pow_le hpprime.two_le hSpos hpow
    simpa [L] using hbound
  have hmid_sub : Pmid ⊆
      Finset.range (Nat.floor (Real.sqrt (S : ℝ)) + 1) := by
    intro p hp
    have hpbig := (Finset.mem_filter.mp hp).1
    have hnot : ¬ S < p ^ 2 := (Finset.mem_filter.mp hp).2
    have hsq : p ^ 2 ≤ S := by omega
    have hpP := ((Nat.mem_primesLE).mp hpbig)
    have hpprime : p.Prime := hpP.2
    have hppos : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have hsqR : (p : ℝ) ^ 2 ≤ (S : ℝ) := by
      have hcast : ((p ^ 2 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hsq
      simpa [Nat.cast_pow] using hcast
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt (S : ℝ) :=
      Real.le_sqrt_of_sq_le hsqR
    have hle_floor : p ≤ Nat.floor (Real.sqrt (S : ℝ)) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg (S : ℝ))).mpr hp_le_sqrt
    exact Finset.mem_range.mpr (by omega)
  have hcard_nat : Pmid.card ≤ Nat.floor (Real.sqrt (S : ℝ)) + 1 := by
    have hc := Finset.card_le_card hmid_sub
    simpa using hc
  have hSge1n : 1 ≤ S := hSpos
  have hSge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSge1n
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (S : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    simpa using hSge1
  have hfloor_le : ((Nat.floor (Real.sqrt (S : ℝ)) : ℕ) : ℝ) ≤
      Real.sqrt (S : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg (S : ℝ))
  have hcardR : (Pmid.card : ℝ) ≤ 2 * Real.sqrt (S : ℝ) := by
    have hcast : (Pmid.card : ℝ) ≤
        ((Nat.floor (Real.sqrt (S : ℝ)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    push_cast at hcast
    linarith
  have hmid_bound : (∑ p ∈ Pmid, (p.log S : ℝ)) ≤
      4 * L * Real.sqrt (S : ℝ) := by
    have hsumle : (∑ p ∈ Pmid, (p.log S : ℝ)) ≤
        ∑ _p ∈ Pmid, (2 * L) := Finset.sum_le_sum hmid_terms
    have hconst : (∑ _p ∈ Pmid, (2 * L)) =
        (Pmid.card : ℝ) * (2 * L) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hLnn : (0 : ℝ) ≤ 2 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcardR hLnn
    calc
      (∑ p ∈ Pmid, (p.log S : ℝ)) ≤ ∑ _p ∈ Pmid, (2 * L) := hsumle
      _ = (Pmid.card : ℝ) * (2 * L) := hconst
      _ ≤ (2 * Real.sqrt (S : ℝ)) * (2 * L) := hmul
      _ = 4 * L * Real.sqrt (S : ℝ) := by ring
  calc
    (∑ p ∈ Nat.primesLE S, (p.log S : ℝ))
        = ∑ p ∈ Pbig, (p.log S : ℝ) := rfl
    _ = (∑ p ∈ Plarge, (p.log S : ℝ)) + (∑ p ∈ Pmid, (p.log S : ℝ)) := hsplit
    _ ≤ 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * L * Real.sqrt (S : ℝ) := add_le_add hlarge_bound hmid_bound
    _ = 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * Real.log (S : ℝ) * Real.sqrt (S : ℝ) := by rfl

/-- Main theorem: for `S ≥ exp 1000` and any pool scale `3 ≤ D` with `D^2 ≤ S`,
the total weighted cost of the new-pool cost function is `< 3/2`. -/
theorem totalCostD_lt_three_halves {D S : ℕ}
    (hS : Real.exp 1000 ≤ (S : ℝ)) (hD3 : 3 ≤ D) (hDsq : D * D ≤ S) :
    totalCost S (costD D S) < 3 / 2 := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := by
    have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
    have hlog := Real.log_le_log (Real.exp_pos 1000) hS
    rw [Real.log_exp] at hlog
    simpa [L] using hlog
  have hLpos : (0 : ℝ) < L := by linarith
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSposR
  have hDpos : 0 < D := by omega
  -- D ≤ sqrt S
  have hD_le_sqrt : (D : ℝ) ≤ Real.sqrt (S : ℝ) := by
    have hsqR : ((D : ℝ) ^ 2) ≤ (S : ℝ) := by
      have hcast : ((D * D : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hDsq
      push_cast at hcast
      nlinarith
    exact Real.le_sqrt_of_sq_le hsqR
  let Psmall : Finset ℕ := (Nat.primesLE S).filter (fun p => p < D)
  let Pbig : Finset ℕ := (Nat.primesLE S).filter (fun p => ¬ p < D)
  let pc : ℕ → ℝ := fun p => primeCost S (costD D S) p
  have hsplit : (∑ p ∈ Psmall, pc p) + (∑ p ∈ Pbig, pc p) =
      ∑ p ∈ Nat.primesLE S, pc p := by
    have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE S)
      (fun p => p < D) pc
    simpa [Psmall, Pbig] using h
  -- small primes bound
  let P2 : Finset ℕ := Psmall.filter (fun p => p = 2)
  let Podd : Finset ℕ := Psmall.filter (fun p => ¬ p = 2)
  have hPsplit : (∑ p ∈ P2, pc p) + (∑ p ∈ Podd, pc p) =
      ∑ p ∈ Psmall, pc p := by
    have h := Finset.sum_filter_add_sum_filter_not Psmall (fun p => p = 2) pc
    simpa [P2, Podd] using h
  have hP2_sum : (∑ p ∈ P2, pc p) ≤ 1 := by
    have hterms : ∀ p ∈ P2, pc p = pc 2 := by
      intro p hp
      have hp2 : p = 2 := (Finset.mem_filter.mp hp).2
      rw [hp2]
    rw [Finset.sum_congr rfl hterms]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard1 : P2.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha2 : a = 2 := (Finset.mem_filter.mp ha).2
      have hb2 : b = 2 := (Finset.mem_filter.mp hb).2
      omega
    have hcardR : (P2.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have hpc2_le : pc 2 ≤ 1 := primeCost_two_le D S
    have hpc2_nonneg : (0 : ℝ) ≤ pc 2 := by
      dsimp [pc]
      unfold primeCost
      apply Finset.sum_nonneg
      intro a _
      rw [costD_two]
      positivity
    calc
      (P2.card : ℝ) * pc 2 ≤ 1 * pc 2 :=
            mul_le_mul_of_nonneg_right hcardR hpc2_nonneg
      _ = pc 2 := by ring
      _ ≤ 1 := hpc2_le
  have hPodd_point : ∀ p ∈ Podd, pc p ≤
      6 / (S : ℝ) + 16 * L / (S : ℝ) := by
    intro p hp
    have hpPs := (Finset.mem_filter.mp hp).1
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
    have hpP := (Finset.mem_filter.mp hpPs).1
    have hpD : p < D := (Finset.mem_filter.mp hpPs).2
    have hpprime : p.Prime := ((Nat.mem_primesLE).mp hpP).2
    have h := small_primeCost_pointwise hS hD3 hpprime hp2 hpD
    simpa [pc, L] using h
  have hPodd_sum : (∑ p ∈ Podd, pc p) ≤
      (Podd.card : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
    have hsumle := Finset.sum_le_sum hPodd_point
    have hconst : (∑ _p ∈ Podd, (6 / (S : ℝ) + 16 * L / (S : ℝ))) =
        (Podd.card : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hsumle.trans_eq hconst
  have hPodd_sub : Podd ⊆ Finset.range D := by
    intro p hp
    have hpPs := (Finset.mem_filter.mp hp).1
    have hpD : p < D := (Finset.mem_filter.mp hpPs).2
    exact Finset.mem_range.mpr hpD
  have hcardD : Podd.card ≤ D := by
    have hc := Finset.card_le_card hPodd_sub
    simpa using hc
  have hcardDR : (Podd.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcardD
  have hC_nonneg : (0 : ℝ) ≤ 6 / (S : ℝ) + 16 * L / (S : ℝ) := by
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  have hPodd_bound : (∑ p ∈ Podd, pc p) ≤
      (D : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
    exact hPodd_sum.trans (mul_le_mul_of_nonneg_right hcardDR hC_nonneg)
  have hsmall_split : (∑ p ∈ Psmall, pc p) ≤
      1 + (D : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
    linarith [hP2_sum, hPodd_bound, hPsplit]
  have hsmall_ratio : (D : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) ≤
      (6 + 16 * L) / Real.sqrt (S : ℝ) := by
    have h1 : (D : ℝ) / (S : ℝ) ≤ 1 / Real.sqrt (S : ℝ) := by
      calc
        (D : ℝ) / (S : ℝ) ≤ Real.sqrt (S : ℝ) / (S : ℝ) := by
          exact div_le_div_of_nonneg_right hD_le_sqrt hSposR.le
        _ = 1 / Real.sqrt (S : ℝ) := by
          have hsqrt_pos : (0 : ℝ) < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSposR
          have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) :=
            Real.mul_self_sqrt hSposR.le
          field_simp [ne_of_gt hsqrt_pos, hSne]
          nlinarith
    have hcalc : (D : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) =
        (6 + 16 * L) * ((D : ℝ) / (S : ℝ)) := by
      field_simp [hSne]
    rw [hcalc]
    have hnum : (0 : ℝ) ≤ 6 + 16 * L := by linarith
    calc
      (6 + 16 * L) * ((D : ℝ) / (S : ℝ))
          ≤ (6 + 16 * L) * (1 / Real.sqrt (S : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hnum
      _ = (6 + 16 * L) / Real.sqrt (S : ℝ) := by ring
  have hsqrt_lower : (L / 4) ^ 4 ≤ Real.sqrt (S : ℝ) := by
    have hq : (L / 4) ^ 8 ≤ Real.exp L := by
      have hL8 : L ^ 8 / 4 ^ 8 ≤ Real.exp L := by
        have h := Real.pow_div_factorial_le_exp (x := L) (n := 8) (by linarith : (0 : ℝ) ≤ L)
        have hfac : ((Nat.factorial 8 : ℕ) : ℝ) ≤ 4 ^ 8 := by norm_num [Nat.factorial]
        have h8 : L ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) ≤ Real.exp L := by
          simpa using h
        have hden : (0 : ℝ) < ((Nat.factorial 8 : ℕ) : ℝ) := by positivity
        have hdiv : L ^ 8 / 4 ^ 8 ≤ L ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hden]
          exact mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ L ^ 8)
        exact hdiv.trans h8
      have hqeq : (L / 4) ^ 8 = L ^ 8 / 4 ^ 8 := by field_simp
      rw [hqeq]
      simpa [Real.exp_log hSposR] using hL8
    have hSexp : Real.exp L = (S : ℝ) := Real.exp_log hSposR
    rw [hSexp] at hq
    have hsq : ((L / 4) ^ 4) ^ 2 ≤ (S : ℝ) := by
      calc ((L / 4) ^ 4) ^ 2 = (L / 4) ^ 8 := by ring
        _ ≤ (S : ℝ) := hq
    exact Real.le_sqrt_of_sq_le hsq
  have hsmall_num : (6 + 16 * L) / Real.sqrt (S : ℝ) ≤ 1 / 4 := by
    have hquarter_pos : (0 : ℝ) < (L / 4) ^ 4 := by positivity
    have hnum_nonneg : (0 : ℝ) ≤ 6 + 16 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_lower hnum_nonneg
    have hdivle : (6 + 16 * L) / Real.sqrt (S : ℝ) ≤
        (6 + 16 * L) / (L / 4) ^ 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hSposR) hquarter_pos]
      exact hmul
    have hratio : (6 + 16 * L) / (L / 4) ^ 4 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hquarter_pos (by norm_num : (0 : ℝ) < 4)]
      -- 4*(6+16L) ≤ (L/4)^4
      have hL4 : (1000 : ℝ) ^ 4 ≤ L ^ 4 := by
        have h : (1000 : ℝ) ≤ L := by linarith
        exact pow_le_pow_left₀ (by norm_num) h 4
      have hqeq : (L / 4) ^ 4 = L ^ 4 / 256 := by field_simp; norm_num
      rw [hqeq]
      have hLmin : (1000 : ℝ) ≤ L := by linarith
      have hL4lin : (1000 : ℝ) ^ 3 * L ≤ L ^ 4 := by
        calc (1000 : ℝ) ^ 3 * L ≤ L ^ 3 * L :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hLmin 3) (by linarith)
          _ = L ^ 4 := by ring
      nlinarith [hL4lin]
    exact hdivle.trans hratio
  have hsmall_final : (∑ p ∈ Psmall, pc p) ≤ 1 + 1 / 4 := by
    calc
      (∑ p ∈ Psmall, pc p)
          ≤ 1 + (D : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := hsmall_split
      _ ≤ 1 + (6 + 16 * L) / Real.sqrt (S : ℝ) := by linarith [hsmall_ratio]
      _ ≤ 1 + 1 / 4 := by linarith [hsmall_num]
  -- big primes bound
  have hbig_eq : (∑ p ∈ Pbig, pc p) =
      (4 / (S : ℝ)) * (∑ p ∈ Pbig, (p.log S : ℝ)) := by
    have hterms : ∀ p ∈ Pbig, pc p = 4 * (p.log S : ℝ) / (S : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hpD : ¬ p < D := (Finset.mem_filter.mp hp).2
      have hp2ne : p ≠ 2 := by omega
      have hpprime : p.Prime := ((Nat.mem_primesLE).mp hpP).2
      exact primeCost_large_eq hpprime hp2ne hpD hSpos
    rw [Finset.sum_congr rfl hterms, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    field_simp [hSne]
  have hbig_sub : Pbig ⊆ Nat.primesLE S := Finset.filter_subset _ _
  have hE : (∑ p ∈ Pbig, (p.log S : ℝ)) ≤
      2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ) := by
    have hall := sum_log_p_le hS
    have hle : (∑ p ∈ Pbig, (p.log S : ℝ)) ≤
        ∑ p ∈ Nat.primesLE S, (p.log S : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hbig_sub
      intro p _ _
      exact Nat.cast_nonneg _
    exact hle.trans (by simpa [L] using hall)
  have hsqrt_div : Real.sqrt (S : ℝ) / (S : ℝ) =
      1 / Real.sqrt (S : ℝ) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSposR
    have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) :=
      Real.mul_self_sqrt hSposR.le
    field_simp [ne_of_gt hsqrt_pos, hSne]
    nlinarith
  have hbig_bound : (∑ p ∈ Pbig, pc p) ≤
      8 * Real.log 4 / L + 16 * L / Real.sqrt (S : ℝ) := by
    rw [hbig_eq]
    have hcoef : (0 : ℝ) ≤ 4 / (S : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hE hcoef
    calc
      (4 / (S : ℝ)) * (∑ p ∈ Pbig, (p.log S : ℝ))
          ≤ (4 / (S : ℝ)) *
              (2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ)) := hmul
      _ = 8 * Real.log 4 / L + 16 * L * (Real.sqrt (S : ℝ) / (S : ℝ)) := by
          field_simp [hSne, ne_of_gt hLpos]
          ring
      _ = 8 * Real.log 4 / L + 16 * L / Real.sqrt (S : ℝ) := by
          rw [hsqrt_div]
          ring
  have hlog4_le3 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (x := (4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hbig_num : 8 * Real.log 4 / L + 16 * L / Real.sqrt (S : ℝ) ≤
      24 / 1000 + 1 / 1000 := by
    have h24 : 8 * Real.log 4 / L ≤ 24 / 1000 := by
      rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [hlog4_le3, hL]
    have hsqrt_lower2 : (L / 4) ^ 4 ≤ Real.sqrt (S : ℝ) := hsqrt_lower
    have hquarter_pos : (0 : ℝ) < (L / 4) ^ 4 := by positivity
    have hnum_nonneg : (0 : ℝ) ≤ 16 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_lower2 hnum_nonneg
    have hdivle : 16 * L / Real.sqrt (S : ℝ) ≤ 16 * L / (L / 4) ^ 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hSposR) hquarter_pos]
      exact hmul
    have hdiv_eq : 16 * L / (L / 4) ^ 4 = 4096 / L ^ 3 := by
      field_simp [ne_of_gt hLpos]
      ring
    rw [hdiv_eq] at hdivle
    have hL3 : (1000 : ℝ) ^ 3 ≤ L ^ 3 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL 3
    have h16 : 4096 / L ^ 3 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3)
        (by norm_num : (0 : ℝ) < 1000)]
      have hsmall : (4096 : ℝ) * 1000 ≤ (1000 : ℝ) ^ 3 := by norm_num
      simpa using hsmall.trans hL3
    linarith
  have htotal_le : totalCost S (costD D S) ≤
      (1 + 1 / 4) + (24 / 1000 + 1 / 1000) := by
    unfold totalCost
    rw [← hsplit]
    exact add_le_add hsmall_final (hbig_bound.trans hbig_num)
  have hnum : (1 + 1 / 4 : ℝ) + (24 / 1000 + 1 / 1000) < (3 : ℝ) / 2 := by norm_num
  linarith

/-! ### The uniform `newCost` used by `Erdos311ResiduePool` -/

/-- Uniform odd-prime cost `1` at `p=2` and `8 p^a / S` otherwise. -/
noncomputable def newCostAll (S : ℕ) : ℕ → ℕ → ℝ :=
  fun p a => if p = 2 then 1 else 8 * ((p : ℝ) ^ a) / (S : ℝ)

@[simp] lemma newCostAll_two (S a : ℕ) : newCostAll S 2 a = 1 := by
  simp [newCostAll]

@[simp] lemma newCostAll_odd {S p a : ℕ} (hp2 : p ≠ 2) :
    newCostAll S p a = 8 * ((p : ℝ) ^ a) / (S : ℝ) := by
  simp [newCostAll, hp2]

lemma primeCost_newCostAll_two_le (S : ℕ) :
    primeCost S (newCostAll S) 2 ≤ 1 := by
  have heq : primeCost S (newCostAll S) 2 = primeCost S (costD 2 S) 2 := by
    unfold primeCost
    apply Finset.sum_congr rfl
    intro a _
    rw [costD_two, newCostAll_two]
  rw [heq]
  exact primeCost_two_le 2 S

lemma primeCost_newCostAll_odd {S p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hS : 0 < S) :
    primeCost S (newCostAll S) p = 8 * (p.log S : ℝ) / (S : ℝ) := by
  unfold primeCost
  rw [sum_Icc_one_eq_sum_range]
  have hterm : ∀ a : ℕ,
      (1 : ℝ) / (p : ℝ) ^ (a + 1) * newCostAll S p (a + 1) =
        8 / (S : ℝ) := by
    intro a
    rw [newCostAll_odd hp2]
    have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ hpR0
    have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    field_simp [hpw, hSne]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The exported sharp intermediate bound for `newCostAll`: at most
`1 + 49/1000` for `S ≥ exp 1000`. -/
theorem totalCost_newCostAll_le_one_add {S : ℕ}
    (hS : Real.exp 1000 ≤ (S : ℝ)) :
    totalCost S (newCostAll S) ≤ 1 + (48 / 1000 + 1 / 1000) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := by
    have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
    have hlog := Real.log_le_log (Real.exp_pos 1000) hS
    rw [Real.log_exp] at hlog
    simpa [L] using hlog
  have hLpos : (0 : ℝ) < L := by linarith
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSposR
  let pc : ℕ → ℝ := fun p => primeCost S (newCostAll S) p
  let P2 : Finset ℕ := (Nat.primesLE S).filter (fun p => p = 2)
  let Podd : Finset ℕ := (Nat.primesLE S).filter (fun p => ¬ p = 2)
  have hsplit : (∑ p ∈ P2, pc p) + (∑ p ∈ Podd, pc p) =
      ∑ p ∈ Nat.primesLE S, pc p := by
    have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE S)
      (fun p => p = 2) pc
    simpa [P2, Podd] using h
  have hP2 : (∑ p ∈ P2, pc p) ≤ 1 := by
    have hterms : ∀ p ∈ P2, pc p = pc 2 := by
      intro p hp
      have hp2 : p = 2 := (Finset.mem_filter.mp hp).2
      rw [hp2]
    rw [Finset.sum_congr rfl hterms]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard1 : P2.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha2 : a = 2 := (Finset.mem_filter.mp ha).2
      have hb2 : b = 2 := (Finset.mem_filter.mp hb).2
      omega
    have hcardR : (P2.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    have hpc2_le : pc 2 ≤ 1 := primeCost_newCostAll_two_le S
    have hpc2_nonneg : (0 : ℝ) ≤ pc 2 := by
      dsimp [pc]
      unfold primeCost
      apply Finset.sum_nonneg
      intro a _
      rw [newCostAll_two]
      positivity
    calc
      (P2.card : ℝ) * pc 2 ≤ 1 * pc 2 :=
        mul_le_mul_of_nonneg_right hcardR hpc2_nonneg
      _ = pc 2 := by ring
      _ ≤ 1 := hpc2_le
  have hPodd_eq : (∑ p ∈ Podd, pc p) =
      (8 / (S : ℝ)) * (∑ p ∈ Podd, (p.log S : ℝ)) := by
    have hterms : ∀ p ∈ Podd, pc p = 8 * (p.log S : ℝ) / (S : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
      have hpprime : p.Prime := ((Nat.mem_primesLE).mp hpP).2
      exact primeCost_newCostAll_odd hpprime hp2 hSpos
    rw [Finset.sum_congr rfl hterms, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    field_simp [hSne]
  have hPodd_sub : Podd ⊆ Nat.primesLE S := Finset.filter_subset _ _
  have hE : (∑ p ∈ Podd, (p.log S : ℝ)) ≤
      2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ) := by
    have hle : (∑ p ∈ Podd, (p.log S : ℝ)) ≤
        ∑ p ∈ Nat.primesLE S, (p.log S : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hPodd_sub
      intro p _ _
      exact Nat.cast_nonneg _
    exact hle.trans (by simpa [L] using sum_log_p_le hS)
  have hPodd_le : (∑ p ∈ Podd, pc p) ≤
      16 * Real.log 4 / L + 32 * L / Real.sqrt (S : ℝ) := by
    rw [hPodd_eq]
    have hcoef : (0 : ℝ) ≤ 8 / (S : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hE hcoef
    calc
      (8 / (S : ℝ)) * (∑ p ∈ Podd, (p.log S : ℝ))
          ≤ (8 / (S : ℝ)) *
              (2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ)) := hmul
      _ = 16 * Real.log 4 / L + 32 * L * (Real.sqrt (S : ℝ) / (S : ℝ)) := by
          field_simp [hSne, ne_of_gt hLpos]
          ring
      _ = 16 * Real.log 4 / L + 32 * L / Real.sqrt (S : ℝ) := by
          have hsqrt_div : Real.sqrt (S : ℝ) / (S : ℝ) =
              1 / Real.sqrt (S : ℝ) := by
            have hsqrt_pos : (0 : ℝ) < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSposR
            have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) :=
              Real.mul_self_sqrt hSposR.le
            field_simp [ne_of_gt hsqrt_pos, hSne]
            nlinarith
          rw [hsqrt_div]
          ring
  have hlog4_le3 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (x := (4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hsqrt_lower : (L / 4) ^ 4 ≤ Real.sqrt (S : ℝ) := by
    have hq : (L / 4) ^ 8 ≤ Real.exp L := by
      have hL8 : L ^ 8 / 4 ^ 8 ≤ Real.exp L := by
        have h := Real.pow_div_factorial_le_exp (x := L) (n := 8) (by linarith : (0 : ℝ) ≤ L)
        have hfac : ((Nat.factorial 8 : ℕ) : ℝ) ≤ 4 ^ 8 := by norm_num [Nat.factorial]
        have h8 : L ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) ≤ Real.exp L := by
          simpa using h
        have hden : (0 : ℝ) < ((Nat.factorial 8 : ℕ) : ℝ) := by positivity
        have hdiv : L ^ 8 / 4 ^ 8 ≤ L ^ 8 / ((Nat.factorial 8 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hden]
          exact mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤ L ^ 8)
        exact hdiv.trans h8
      have hqeq : (L / 4) ^ 8 = L ^ 8 / 4 ^ 8 := by field_simp
      rw [hqeq]
      simpa [Real.exp_log hSposR] using hL8
    have hSexp : Real.exp L = (S : ℝ) := Real.exp_log hSposR
    rw [hSexp] at hq
    have hsq : ((L / 4) ^ 4) ^ 2 ≤ (S : ℝ) := by
      calc ((L / 4) ^ 4) ^ 2 = (L / 4) ^ 8 := by ring
        _ ≤ (S : ℝ) := hq
    exact Real.le_sqrt_of_sq_le hsq
  have hPodd_num : 16 * Real.log 4 / L + 32 * L / Real.sqrt (S : ℝ) ≤
      48 / 1000 + 1 / 1000 := by
    have hfirst : 16 * Real.log 4 / L ≤ 48 / 1000 := by
      rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [hlog4_le3, hL]
    have hquarter_pos : (0 : ℝ) < (L / 4) ^ 4 := by positivity
    have hnum_nonneg : (0 : ℝ) ≤ 32 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_lower hnum_nonneg
    have hdivle : 32 * L / Real.sqrt (S : ℝ) ≤ 32 * L / (L / 4) ^ 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hSposR) hquarter_pos]
      exact hmul
    have hdiv_eq : 32 * L / (L / 4) ^ 4 = 8192 / L ^ 3 := by
      field_simp [ne_of_gt hLpos]
      ring
    rw [hdiv_eq] at hdivle
    have hL3 : (1000 : ℝ) ^ 3 ≤ L ^ 3 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL 3
    have hsecond : 8192 / L ^ 3 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3)
        (by norm_num : (0 : ℝ) < 1000)]
      have hsmall : (8192 : ℝ) * 1000 ≤ (1000 : ℝ) ^ 3 := by norm_num
      simpa using hsmall.trans hL3
    linarith
  calc
    totalCost S (newCostAll S)
        = ∑ p ∈ Nat.primesLE S, pc p := rfl
    _ = (∑ p ∈ P2, pc p) + (∑ p ∈ Podd, pc p) := hsplit.symm
    _ ≤ 1 + (48 / 1000 + 1 / 1000) := by
        exact add_le_add hP2 (hPodd_le.trans hPodd_num)

/-- Stronger formulation answering Q40: total cost is below `3/2`. -/
theorem totalCost_newCostAll_lt_three_halves {S : ℕ}
    (hS : Real.exp 1000 ≤ (S : ℝ)) :
    totalCost S (newCostAll S) < 3 / 2 := by
  have h := totalCost_newCostAll_le_one_add hS
  norm_num at h ⊢
  linarith

/-- Total cost of `newCostAll` is `< 2 - 1 / lcm(1..S)` for `S ≥ exp 1000`. -/
theorem totalCost_newCostAll_lt_two_sub {S : ℕ}
    (hS : Real.exp 1000 ≤ (S : ℝ)) :
    totalCost S (newCostAll S) < 2 - 1 / (Nat.lcmUpto S : ℝ) := by
  have htotal_lt := totalCost_newCostAll_lt_three_halves hS
  have hS2 : 2 ≤ S := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1000 := by
      have := Real.add_one_le_exp 1000
      linarith
    have h2R : (2 : ℝ) ≤ (S : ℝ) := hexp2.trans hS
    exact_mod_cast h2R
  have h2dvd : 2 ∣ Nat.lcmUpto S := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (s := Finset.Icc 1 S) (f := id) (b := 2)
      (by simp [hS2])
  have hQpos : 0 < Nat.lcmUpto S := Nat.lcmUpto_pos S
  have hQ2 : (2 : ℝ) ≤ (Nat.lcmUpto S : ℝ) := by
    have : 2 ≤ Nat.lcmUpto S := Nat.le_of_dvd hQpos h2dvd
    exact_mod_cast this
  have hQposR : (0 : ℝ) < (Nat.lcmUpto S : ℝ) := by exact_mod_cast hQpos
  have hinv : 1 / (Nat.lcmUpto S : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num) hQ2
  linarith

end Erdos311NewCost

/-!
# Arbitrary-target fraction representation gives a residue pool

Credit: Liu and Sawhney (arXiv:2404.07113) for the overall circle-method / pool
programme; the base assembly is `Solution/Base.lean`.

This file formalizes the elementary bridge: if every numerator `a` at scale
`r` allows a distinct unit-fraction representation with denominators dividing
`lcm(1,...,r)` and height `H(r) = r * floor(1000 (log r)^2)`, then `H(r)` is a
residue pool up to scale `S` as soon as `2S < lcm(1,...,r)`.
-/

open scoped BigOperators

namespace Erdos311BootstrapEndgame

noncomputable def H (r : ℕ) : ℕ :=
  r * Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ))

/-- Arbitrary-target smooth fraction representation at scale `r`. -/
def ArbitraryFractionAt (r : ℕ) : Prop :=
  ∀ a : ℕ, Nat.lcmUpto r < 2 * a → a ≤ Nat.lcmUpto r →
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto r) ∧
      (∀ n ∈ B, n ≤ H r) ∧
      (∑ n ∈ B, (Nat.lcmUpto r : ℝ) / (n : ℝ)) = (a : ℝ)

/-- Residue-pool predicate, identical to `ResiduePool` above. -/
def ResiduePool (D S : ℕ) : Prop :=
  ∀ (p : ℕ) (r : ZMod p), p.Prime → D < p → p ≤ S →
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ D) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ 1

lemma not_prime_dvd_lcmUpto_of_lt {r p : ℕ} (hp : p.Prime) (hpgt : r < p) :
    ¬ p ∣ Nat.lcmUpto r := by
  intro hdvd
  have hQne : Nat.lcmUpto r ≠ 0 := Nat.lcmUpto_ne_zero r
  have hmem : p ∈ (Nat.lcmUpto r).primeFactors :=
    (Nat.mem_primeFactors).mpr ⟨hp, hdvd, hQne⟩
  rw [Nat.primeFactors_lcmUpto r] at hmem
  have hle : p ≤ r := (Nat.mem_primesLE.mp hmem).1
  omega

lemma one_le_floor_W {r : ℕ} (hr : 3 ≤ r) :
    1 ≤ Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hexp : Real.exp 1 < (r : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three hrR
  have hlog1 : 1 < Real.log (r : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hge : (1 : ℝ) ≤ 1000 * (Real.log (r : ℝ)) ^ (2 : ℕ) := by
    have hsq : 1 ≤ (Real.log (r : ℝ)) ^ (2 : ℕ) := by
      have hpos : 0 < Real.log (r : ℝ) := by linarith
      nlinarith
    nlinarith
  have hge' : ((1 : ℕ) : ℝ) ≤ 1000 * (Real.log (r : ℝ)) ^ (2 : ℕ) := by simpa using hge
  exact Nat.le_floor hge'

lemma H_ge_r {r : ℕ} (hr : 3 ≤ r) : r ≤ H r := by
  have hW := one_le_floor_W hr
  unfold H
  calc
    r = r * 1 := (Nat.mul_one r).symm
    _ ≤ r * Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) :=
        Nat.mul_le_mul_left r hW

lemma arbitraryFractionAt_to_residuePool
    {r S : ℕ} (hr : 3 ≤ r)
    (hAF : ArbitraryFractionAt r)
    (hLgt : 2 * S < Nat.lcmUpto r) :
    ResiduePool (H r) S := by
  classical
  intro p ρ hp hpD hpS
  have hrH : r ≤ H r := H_ge_r hr
  have hrp : r < p := lt_of_le_of_lt hrH hpD
  have hp_ne_zero : p ≠ 0 := hp.ne_zero
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp_ne_zero⟩
  let L : ℕ := Nat.lcmUpto r
  have hLpos : 0 < L := Nat.lcmUpto_pos r
  have hLne : L ≠ 0 := Nat.lcmUpto_ne_zero r
  have hLgt' : 2 * S < L := by simpa [L] using hLgt
  have hp_not_dvd_L : ¬ p ∣ L := by
    simpa [L] using not_prime_dvd_lcmUpto_of_lt hp hrp
  have hLz : (L : ZMod p) ≠ 0 := by
    intro hz
    exact hp_not_dvd_L ((ZMod.natCast_eq_zero_iff L p).mp hz)
  -- choose numerator a in (L/2, L] in the residue class L * ρ modulo p
  let lo : ℕ := L / 2 + 1
  let hi : ℕ := L
  have hlen : p ≤ hi - lo + 1 := by
    have hSle : S ≤ L / 2 := by omega
    have hpS' : p ≤ S := hpS
    have hhalf : hi - lo + 1 = L - L / 2 := by
      dsimp [lo, hi]
      omega
    have hhalf_ge : S ≤ L - L / 2 := by
      have hcases : L % 2 = 0 ∨ L % 2 = 1 := by omega
      have hdivmod : L = 2 * (L / 2) + L % 2 := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod L 2).symm
      rcases hcases with heven | hodd
      · have hLhalf : L = 2 * (L / 2) := by omega
        omega
      · have hLhalf : L = 2 * (L / 2) + 1 := by omega
        omega
    omega
  have hlolehi : lo ≤ hi := by
    dsimp [lo, hi]; omega
  let z : ZMod p := (L : ZMod p) * ρ
  obtain ⟨a, ha_lo, ha_le, _, ha_res⟩ :=
    Erdos311LocalPool.exists_nat_rep_Icc_zmod p lo hi hp.pos hlolehi hlen z
  have ha_gt_half : L < 2 * a := by
    dsimp [lo] at ha_lo
    omega
  have ha_le_L : a ≤ L := by simpa [hi] using ha_le
  obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ := hAF a ha_gt_half ha_le_L
  -- convert the real representation identity to a natural-number identity
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => lt_of_lt_of_le (by norm_num) (hB2 b hb)
  have hBsum_nat : (∑ b ∈ B, L / b) = a := by
    have hreal : ((∑ b ∈ B, L / b : ℕ) : ℝ) = (a : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (∑ b ∈ B, ((L / b : ℕ) : ℝ))
            = ∑ b ∈ B, (L : ℝ) / (b : ℝ) := by
              apply Finset.sum_congr rfl
              intro b hb
              have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hBpos b hb))
              have hbdvd : b ∣ L := by
                have := hBdiv b hb
                simpa [L] using this
              rw [Nat.cast_div hbdvd hbne]
        _ = (a : ℝ) := by simpa [L] using hBsum
    exact_mod_cast hreal
  -- every b is invertible modulo p
  have hBz : ∀ b ∈ B, (b : ZMod p) ≠ 0 := by
    intro b hb hzero
    have hdvd : p ∣ b := by
      have := (ZMod.natCast_eq_zero_iff b p).mp hzero
      exact this
    have hbdvd : b ∣ L := by
      have := hBdiv b hb
      simpa [L] using this
    exact hp_not_dvd_L (dvd_trans hdvd hbdvd)
  -- modular inversion identity
  have hsum_inv : (∑ b ∈ B, ((b : ZMod p)⁻¹)) = ρ := by
    have hcast_nat : (∑ b ∈ B, ((L / b : ℕ) : ZMod p)) = (a : ZMod p) := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hBsum_nat
      rwa [Nat.cast_sum] at h
    have hstep : (∑ b ∈ B, ((L / b : ℕ) : ZMod p)) =
        (L : ZMod p) * (∑ b ∈ B, ((b : ZMod p)⁻¹)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hbdvd : b ∣ L := by
        have := hBdiv b hb
        simpa [L] using this
      have hbz := hBz b hb
      have hdivcast : ((L / b : ℕ) : ZMod p) = (L : ZMod p) / (b : ZMod p) := by
        exact Nat.cast_div hbdvd hbz
      rw [hdivcast, div_eq_mul_inv]
    have hLsum : (L : ZMod p) * (∑ b ∈ B, ((b : ZMod p)⁻¹)) = z := by
      rw [← hstep]
      exact hcast_nat.trans ha_res
    have := congrArg (fun x : ZMod p => (L : ZMod p)⁻¹ * x) hLsum
    simpa [z, ← mul_assoc, hLz] using this
  refine ⟨B, ?_, hsum_inv, ?_⟩
  · intro b hb
    exact ⟨by have := hB2 b hb; omega, hBle b hb⟩
  · -- reciprocal cost ≤ 1
    have hBsumR : (∑ b ∈ B, (L : ℝ) / (b : ℝ)) = (a : ℝ) := by simpa [L] using hBsum
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hcost : (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) = (a : ℝ) / (L : ℝ) := by
      have hterm : ∀ b ∈ B, (1 : ℝ) / (b : ℝ) =
          ((L : ℝ) / (b : ℝ)) / (L : ℝ) := by
        intro b hb
        have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hBpos b hb))
        field_simp [hLposR.ne', hbne]
      calc
        (∑ b ∈ B, (1 : ℝ) / (b : ℝ))
            = ∑ b ∈ B, ((L : ℝ) / (b : ℝ)) / (L : ℝ) :=
              Finset.sum_congr rfl hterm
        _ = (∑ b ∈ B, (L : ℝ) / (b : ℝ)) / (L : ℝ) := by rw [Finset.sum_div]
        _ = (a : ℝ) / (L : ℝ) := by rw [hBsumR]
    have haL : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast ha_le_L
    calc
      (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) = (a : ℝ) / (L : ℝ) := hcost
      _ ≤ (L : ℝ) / (L : ℝ) := by
          exact div_le_div_of_nonneg_right haL hLposR.le
      _ = 1 := by field_simp [hLposR.ne']

/-- Scale choice: for every `R0`, all sufficiently large `S` allow `r ≥ R0`
such that `lcm(1,...,r) > 2S` and `H r` is a residue pool up to `S`, with
`0 < H r ≤ S`. -/
theorem exists_residuePool_of_arbitraryFraction
    {R0 : ℕ} (hAF : ∀ r : ℕ, R0 ≤ r → ArbitraryFractionAt r) :
    ∃ S0 : ℕ, ∀ S : ℕ, S0 ≤ S →
      ∃ r : ℕ, R0 ≤ r ∧ 3 ≤ r ∧ 2 * S < Nat.lcmUpto r ∧
        (r : ℝ) ≤ 101 * Real.log (S : ℝ) ∧
        ResiduePool (H r) S ∧ 0 < H r ∧ H r ≤ S := by
  classical
  let M : ℕ := max 1000 (R0 + 10)
  -- S0 is chosen so that log S >= M for all S >= S0.
  exists Nat.ceil (Real.exp (M : ℝ))
  intro S hS
  have hSge_exp : Real.exp (M : ℝ) ≤ (S : ℝ) := by
    have h1 : Real.exp (M : ℝ) ≤ (Nat.ceil (Real.exp (M : ℝ)) : ℝ) :=
      Nat.le_ceil (Real.exp (M : ℝ))
    have h2 : (Nat.ceil (Real.exp (M : ℝ)) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  let L : ℝ := Real.log (S : ℝ)
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos (M : ℝ)) hSge_exp
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hL_ge_M : (M : ℝ) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos (M : ℝ)) hSge_exp
    rw [Real.log_exp] at h
    simpa [L] using h
  have hM1000 : (1000 : ℝ) ≤ (M : ℝ) := by
    have : (1000 : ℕ) ≤ M := le_max_left _ _
    exact_mod_cast this
  have hMR0 : (R0 : ℝ) + 10 ≤ (M : ℝ) := by
    have : R0 + 10 ≤ M := le_max_right _ _
    have h' : ((R0 + 10 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
    simpa using h'
  have hL1000 : (1000 : ℝ) ≤ L := le_trans hM1000 hL_ge_M
  have hLpos : (0 : ℝ) < L := by linarith
  have hL_R0 : (R0 : ℝ) ≤ L := by linarith
  let r : ℕ := Nat.ceil (100 * L)
  have hr_ge_real : 100 * L ≤ (r : ℝ) := Nat.le_ceil (100 * L)
  have hr_lt_real : (r : ℝ) < 100 * L + 1 := by
    simpa [r] using (Nat.ceil_lt_add_one (a := 100 * L) (by positivity : 0 ≤ 100 * L))
  have hr_le_101 : (r : ℝ) ≤ 101 * L := by
    have hL1 : (1 : ℝ) ≤ L := by linarith
    nlinarith
  have hrR0 : R0 ≤ r := by
    have h100 : (100 : ℝ) * L ≤ (r : ℝ) := hr_ge_real
    have hR0leL : (R0 : ℝ) ≤ L := hL_R0
    have : (R0 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hr3 : 3 ≤ r := by
    have h300 : (100 : ℝ) * L ≤ (r : ℝ) := hr_ge_real
    have : (3 : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hLcm_gt : 2 * S < Nat.lcmUpto r := by
    have hr6 : 6 ≤ r := by
      have h6R : (6 : ℝ) ≤ (r : ℝ) := by nlinarith [hr_ge_real, hL1000]
      exact_mod_cast h6R
    have hlcm_log := Erdos311PhaseMix.half_log_two_mul_le_log_lcmUpto r hr6
    have hlog2 : (0.6 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_gt : 2 * L < Real.log (Nat.lcmUpto r : ℝ) := by
      have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have hcoef : (0.3 : ℝ) < Real.log 2 / 2 := by linarith
      have hstep1 : (0.3 : ℝ) * (100 * L) ≤ (Real.log 2 / 2) * (r : ℝ) := by
        apply mul_le_mul hcoef.le hr_ge_real (by positivity) (by linarith)
      have hstep2 : 2 * L < (0.3 : ℝ) * (100 * L) := by nlinarith
      linarith
    have hexpS : Real.exp (2 * L) = (S : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L := by norm_num
      rw [h2, Real.exp_nat_mul, Real.exp_log hSposR]
    have hLcmpos : (0 : ℝ) < (Nat.lcmUpto r : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos r
    have hexp_lt := Real.exp_lt_exp.mpr hlog_gt
    rw [hexpS, Real.exp_log hLcmpos] at hexp_lt
    have h2S_lt_sq : (2 : ℝ) * (S : ℝ) < (S : ℝ) ^ 2 := by
      have hSgt2 : (2 : ℝ) < (S : ℝ) := by
        have hMge : (2 : ℝ) ≤ (M : ℝ) := by linarith
        have hLexp : (2 : ℝ) < Real.exp (M : ℝ) := by
          have := Real.exp_pos (M : ℝ)
          -- e^M >= M+1 > 2
          have h := Real.add_one_le_exp (M : ℝ)
          linarith
        linarith
      nlinarith
    have hreal : ((2 * S : ℕ) : ℝ) < (Nat.lcmUpto r : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hHpos : 0 < H r := by
    have hrH : r ≤ H r := H_ge_r hr3
    omega
  have hHleS : H r ≤ S := by
    -- H r <= r * 1000 * (log r)^2 <= 101 L * 1000 * (101 L)^2
    have hlogr_le : Real.log (r : ℝ) ≤ (r : ℝ) := Real.log_le_self (by positivity)
    have hrposR : (0 : ℝ) < (r : ℝ) := by positivity
    have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      exact Real.log_nonneg hr1
    have hstep : (H r : ℝ) ≤ (r : ℝ) * (1000 * ((r : ℝ)) ^ 2) := by
      have hfloor : ((Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) : ℕ) : ℝ)
          ≤ 1000 * (Real.log (r : ℝ)) ^ (2 : ℕ) := by
        exact Nat.floor_le (by positivity)
      have hHcast : (H r : ℝ) =
          (r : ℝ) * (Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) : ℝ) := by
        simp [H]
      rw [hHcast]
      have hsqmono : (Real.log (r : ℝ)) ^ (2 : ℕ) ≤ (r : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hlogr_nonneg hlogr_le 2
      have hmul := mul_le_mul_of_nonneg_left hfloor (by positivity : (0 : ℝ) ≤ (r : ℝ))
      calc
        (r : ℝ) * (Nat.floor (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) : ℝ)
            ≤ (r : ℝ) * (1000 * (Real.log (r : ℝ)) ^ (2 : ℕ)) := hmul
        _ ≤ (r : ℝ) * (1000 * (r : ℝ) ^ (2 : ℕ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [hsqmono]
    have hbound : (H r : ℝ) ≤ 1000 * (101 : ℝ) ^ 3 * L ^ 3 := by
      have hrnonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
      have hr2 : (r : ℝ) ^ 2 ≤ (101 * L) ^ 2 :=
        pow_le_pow_left₀ hrnonneg hr_le_101 2
      have h1 : (r : ℝ) * (1000 * (r : ℝ) ^ 2) ≤ (101 * L) * (1000 * (101 * L) ^ 2) := by
        apply mul_le_mul hr_le_101 ?_ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left hr2 (by norm_num)
      nlinarith [hstep, h1]
    have hexpL : (S : ℝ) = Real.exp L := by simp [L, Real.exp_log hSposR]
    have hquarter : (L / 4) ^ 8 ≤ (S : ℝ) := by
      have h := Erdos311DirectOracle.Schedule.quarter_pow_eight_le_exp L hLpos.le
      rwa [hexpL]
    have hkey : 1000 * (101 : ℝ) ^ 3 * L ^ 3 ≤ (L / 4) ^ 8 := by
      have hL5 : (1000 : ℝ) ^ 5 ≤ L ^ 5 := by
        exact pow_le_pow_left₀ (by norm_num) hL1000 5
      have hcoef : 1000 * (101 : ℝ) ^ 3 * 65536 ≤ (1000 : ℝ) ^ 5 := by norm_num
      have hcoefL3 : (1000 * (101 : ℝ) ^ 3 * 65536) * L ^ 3 ≤
          (1000 : ℝ) ^ 5 * L ^ 3 := by
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      have hL5L3 : (1000 : ℝ) ^ 5 * L ^ 3 ≤ L ^ 5 * L ^ 3 := by
        exact mul_le_mul_of_nonneg_right hL5 (by positivity)
      have hL8 : L ^ 5 * L ^ 3 = L ^ 8 := by ring
      have hRHS : (L / 4) ^ 8 = L ^ 8 / 65536 := by
        field_simp
        ring
      rw [hRHS, le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)]
      calc
        1000 * (101 : ℝ) ^ 3 * L ^ 3 * 65536
            = (1000 * (101 : ℝ) ^ 3 * 65536) * L ^ 3 := by ring
        _ ≤ (1000 : ℝ) ^ 5 * L ^ 3 := hcoefL3
        _ ≤ L ^ 5 * L ^ 3 := hL5L3
        _ = L ^ 8 := hL8
    have hreal_le : (H r : ℝ) ≤ (S : ℝ) := by
      calc
        (H r : ℝ) ≤ 1000 * (101 : ℝ) ^ 3 * L ^ 3 := hbound
        _ ≤ (L / 4) ^ 8 := hkey
        _ ≤ (S : ℝ) := hquarter
    exact_mod_cast hreal_le
  have hres : ResiduePool (H r) S :=
    arbitraryFractionAt_to_residuePool hr3 (hAF r hrR0) hLcm_gt
  exact ⟨r, hrR0, hr3, hLcm_gt, hr_le_101, hres, hHpos, hHleS⟩


end Erdos311BootstrapEndgame

/-!
# General smooth-cover to `delta(N)` transfer theorems (Erdős 311)

This file contains no pool construction: it isolates the real-analysis endgame
from a smooth-denominator covering identity to upper bounds for
`Erdos311.delta`.

Given a height function `H(S)` such that for all large `S` there is a set `B`
of divisors of `lcm(1,...,S)` with reciprocal sum `1 - 1/lcm(1,...,S)` and
elements at most `H(S)`, we transfer this to a bound on `delta(N)`.

Two concrete height regimes are proved:

* `H(S) = C * S * (log S) ^ (1 + theta)` for `0 <= theta <= 1`, giving
  `delta(N) <= exp(-c * N / (log N) ^ (2 + theta))`.  This includes
  the milestone regime `theta = 1/2`.

* `H(S) = C * S * log S * (log log S)^3 * (log log log S)^4`, giving the
  main target shape
  `delta(N) <= exp(-c * N / (log N * (log log N)^4))`.

The base covering-to-delta inequality (`delta_le_of_smooth_cover`, using
Chebyshev's lower bound for `log lcmUpto`) is from the group's base file
`Solution/Base.lean`; the asymptotic transfer argument here is a general
version of its `delta_rate_of_smooth_covering`.
-/


open scoped BigOperators Topology
open Filter Topology

namespace Erdos311Transfer

/-- Crude divisibility bound `(n+1)^2 ≤ 2^n` for `n ≥ 6`. -/
lemma sq_add_one_le_two_pow (n : ℕ) (hn : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hquad : (n + 2) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
      calc
        (n + 1 + 1) ^ 2 = (n + 2) ^ 2 := by ring
        _ ≤ 2 * (n + 1) ^ 2 := hquad
        _ ≤ 2 * 2 ^ n := by nlinarith
        _ = 2 ^ (n + 1) := by ring

/-- Lower bound `log lcm(1,...,S) ≥ (log 2 / 2) S` for `S ≥ 6`. -/
lemma half_log_two_mul_le_log_lcmUpto (S : ℕ) (hS : 6 ≤ S) :
    (Real.log 2 / 2) * (S : ℝ) ≤ Real.log (Nat.lcmUpto S : ℝ) := by
  have hsq := sq_add_one_le_two_pow S hS
  have hsqR : (((S : ℝ) + 1) ^ 2) ≤ (2 : ℝ) ^ S := by
    have hcast : ((S + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast hsq
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hS1pos : 0 < (S : ℝ) + 1 := by positivity
  have hlog := Real.log_le_log (pow_pos hS1pos 2) hsqR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlogS1 : Real.log ((S : ℝ) + 1) ≤ (Real.log 2 / 2) * (S : ℝ) := by
    have hlog' : (2 : ℝ) * Real.log ((S : ℝ) + 1) ≤ (S : ℝ) * Real.log 2 := by
      simpa [mul_comm] using hlog
    linarith
  have htwo := Chebyshev.two_pow_le_mul_lcmUpto S
  have htwoR : (2 : ℝ) ^ S ≤ ((S : ℝ) + 1) * (Nat.lcmUpto S : ℝ) := by
    have hcast : ((2 ^ S : ℕ) : ℝ) ≤ (((S + 1) * Nat.lcmUpto S : ℕ) : ℝ) := by
      exact_mod_cast htwo
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hLpos : 0 < (Nat.lcmUpto S : ℝ) := by exact_mod_cast Nat.lcmUpto_pos S
  have hlog2 := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) S) htwoR
  rw [Real.log_pow, Real.log_mul hS1pos.ne' hLpos.ne'] at hlog2
  linarith

/-- A covering identity `∑_{n∈B} 1/n = 1 - 1/lcm(1,...,S)` with `B ⊆ {1,...,N}`
bounds `delta(N)` by `exp(-(log 2 / 2) S)`. -/
lemma delta_le_of_smooth_cover {N S : ℕ} {B : Finset ℕ} (hS : 6 ≤ S)
    (hBsub : B ⊆ Finset.Icc 1 N)
    (hBsum : ∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ)) :
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := by
  have hsub : 1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 / (Nat.lcmUpto S : ℝ) := by
    linarith
  have hne : 1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ) ≠ 0 := by
    rw [hsub]
    have hLpos : 0 < (Nat.lcmUpto S : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos S
    positivity
  have hdelta : Erdos311.delta N ≤
      |1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| := by
    rw [Erdos311.delta]
    have hmem : |1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| ∈
        {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Finset.Icc 1 N,
          x = |1 - ∑ n ∈ A, (1 : ℝ) / n|} := by
      refine ⟨abs_ne_zero.mpr hne, B, hBsub, rfl⟩
    refine csInf_le ?_ hmem
    refine ⟨0, ?_⟩
    rintro x ⟨_, A, _, rfl⟩
    exact abs_nonneg _
  have habs : |1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| = 1 / (Nat.lcmUpto S : ℝ) := by
    rw [hsub]
    have hLpos : 0 < (Nat.lcmUpto S : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos S
    exact abs_of_pos (by positivity)
  have hLpos : 0 < (Nat.lcmUpto S : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos S
  have hexp_eq : (1 : ℝ) / (Nat.lcmUpto S : ℝ) =
      Real.exp (-Real.log (Nat.lcmUpto S : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hLpos, one_div]
  have hlogL : (Real.log 2 / 2) * (S : ℝ) ≤ Real.log (Nat.lcmUpto S : ℝ) :=
    half_log_two_mul_le_log_lcmUpto S hS
  calc
    Erdos311.delta N ≤ |1 - ∑ n ∈ B, (1 : ℝ) / (n : ℝ)| := hdelta
    _ = 1 / (Nat.lcmUpto S : ℝ) := habs
    _ = Real.exp (-Real.log (Nat.lcmUpto S : ℝ)) := hexp_eq
    _ ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := by
      exact Real.exp_le_exp.mpr (by linarith)

/-- General exponent transfer.  If for all large `S` there is a covering of
`1 - 1/lcmUpto S` by distinct divisors of `lcmUpto S` of size at most
`C * S * (log S)^a`, with `1 ≤ a ≤ 3`, then
`delta(N) ≤ exp(-c N / (log N)^a)` for all large `N`. -/
theorem delta_rate_log_rpow_of_smooth_covering
    (C a : ℝ) (S0 : ℕ)
    (hC : 0 < C) (ha1 : 1 ≤ a) (ha3 : a ≤ 3)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ a) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤
          Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ a) := by
  have ha_pos : 0 < a := by linarith
  let c0 : ℝ := 1 / (2 * (C + 1))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le : c0 ≤ 1 := by
    dsimp [c0]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hCc0 : C * c0 ≤ 1 / 2 := by
    dsimp [c0]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hlog2pos : 0 < Real.log 2 / 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  -- `x / (log x)^3 → atTop`.
  have hquot3 : Tendsto (fun x : ℝ => x / (Real.log x) ^ 3) atTop atTop := by
    have h0lim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 3 one_ne_zero)
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 3 / x := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      positivity
    have hlimGT : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0lim hpos
    have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ 3 / x)⁻¹) atTop atTop :=
      hlimGT.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    field_simp [hxpos.ne', (pow_ne_zero 3 hlogpos.ne')]
  -- `x / (log x)^a → atTop` since `a ≤ 3`.
  have hquotA : Tendsto (fun x : ℝ => x / (Real.log x) ^ a) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hquot3
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      simpa using h
    have hdenpos : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
    have hle_den : (Real.log x) ^ a ≤ (Real.log x) ^ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le hlog1 ha3
      simpa using h
    exact div_le_div_of_nonneg_left hxpos.le hdenpos hle_den
  have hlimNat : Tendsto (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ a) atTop atTop :=
    hquotA.comp tendsto_natCast_atTop_atTop
  let M : ℝ := max ((S0 : ℝ) + 1) 7
  have hMpos : 0 < M := by
    dsimp [M]
    have : (0 : ℝ) ≤ (S0 : ℝ) := Nat.cast_nonneg S0
    positivity
  have hge : ∀ᶠ N : ℕ in atTop, M / c0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ a :=
    hlimNat.eventually_ge_atTop (M / c0)
  have hEvent : ∀ᶠ N : ℕ in atTop,
      M ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a ∧ 3 ≤ N := by
    filter_upwards [hge, Filter.eventually_ge_atTop 3] with N hge hN3
    refine ⟨?_, hN3⟩
    have hmul : c0 * (M / c0) ≤ c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ a) :=
      mul_le_mul_of_nonneg_left hge hc0_pos.le
    have hleft : c0 * (M / c0) = M := by field_simp [hc0_pos.ne']
    have hright : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ a) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a := by rw [mul_div_assoc]
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEvent
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · exact div_pos (mul_pos hlog2pos hc0_pos) (by norm_num)
  intro N hN
  obtain ⟨hMle, hN3⟩ := hN0 N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hExpN : Real.exp 1 ≤ (N : ℝ) := by
      exact le_of_lt (lt_of_lt_of_le Real.exp_one_lt_three h3N)
    have h := Real.log_le_log (Real.exp_pos 1) hExpN
    simpa using h
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hdenNpos : 0 < (Real.log (N : ℝ)) ^ a := Real.rpow_pos_of_pos hlogNpos a
  have hdenN1 : 1 ≤ (Real.log (N : ℝ)) ^ a := Real.one_le_rpow hlogN1 ha_pos.le
  let x : ℝ := c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a
  have hx7 : 7 ≤ x := le_trans (le_max_right _ _) hMle
  have hxS0 : (S0 : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) hMle
  let S : ℕ := Nat.floor x
  have hSge_half : x / 2 ≤ (S : ℝ) := by
    have hlt : x < (S : ℝ) + 1 := Nat.lt_floor_add_one x
    have hxhalf : x / 2 ≤ x - 1 := by linarith
    linarith
  have hSge_S0 : S0 ≤ S := by
    have hlt : x < (S : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcast : (S0 : ℝ) < (S : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hcast)
  have hSge6 : 6 ≤ S := by
    have hlt : x < (S : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcast : (6 : ℝ) < (S : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hcast)
  have hSpos : 0 < S := by omega
  have hSle_x : (S : ℝ) ≤ x := Nat.floor_le (by positivity : 0 ≤ x)
  have hx_le_N : x ≤ (N : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hdenNpos]
    have hNnonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
    have h1 : c0 * (N : ℝ) ≤ 1 * (N : ℝ) := by
      nlinarith [hc0_le, hNnonneg]
    have h2 : 1 * (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ a := by
      nlinarith [hdenN1, hNnonneg]
    linarith
  have hSle_N : S ≤ N := by
    have hcast : (S : ℝ) ≤ (N : ℝ) := le_trans hSle_x hx_le_N
    exact_mod_cast hcast
  rcases hcov S hSge_S0 with ⟨B, hB1, hBdiv, hBle, hBsum⟩
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hB1 n hn, ?_⟩
    have hlogS_le_logN : Real.log (S : ℝ) ≤ Real.log (N : ℝ) := by
      have hSpos' : 0 < (S : ℝ) := by exact_mod_cast hSpos
      have hSN' : (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSle_N
      exact Real.log_le_log hSpos' hSN'
    have hlogS_nonneg : 0 ≤ Real.log (S : ℝ) := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      exact Real.log_nonneg hS1
    have hpow_le : (Real.log (S : ℝ)) ^ a ≤
        (Real.log (N : ℝ)) ^ a := by
      exact Real.rpow_le_rpow hlogS_nonneg hlogS_le_logN ha_pos.le
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ a := hBle n hn
    have hstep2 : C * (S : ℝ) * (Real.log (S : ℝ)) ^ a ≤
        C * (S : ℝ) * (Real.log (N : ℝ)) ^ a := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hpow_le hCS
    have hSle_x' : (S : ℝ) ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a := hSle_x
    have hstep3 : C * (S : ℝ) * (Real.log (N : ℝ)) ^ a ≤
        C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) *
          (Real.log (N : ℝ)) ^ a := by
      have hCS : C * (S : ℝ) ≤ C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) :=
        mul_le_mul_of_nonneg_left hSle_x' hC.le
      have hdennonneg : 0 ≤ (Real.log (N : ℝ)) ^ a :=
        Real.rpow_nonneg hlogNpos.le _
      exact mul_le_mul_of_nonneg_right hCS hdennonneg
    have hstep4 : C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) *
          (Real.log (N : ℝ)) ^ a = C * c0 * (N : ℝ) := by
      field_simp [hdenNpos.ne']
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      have hNnonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
      nlinarith [hCc0, hNnonneg]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hBsub hBsum
  have hS_lower : (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
      (Real.log (N : ℝ)) ^ a ≤ (Real.log 2 / 2) * (S : ℝ) := by
    have hmul : (Real.log 2 / 2) * (x / 2) ≤ (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hleft : (Real.log 2 / 2) * (x / 2) =
        (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
          (Real.log (N : ℝ)) ^ a := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    linarith
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ a := by
    have h1 : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ a ≤ (Real.log 2 / 2) * (S : ℝ) := by
      simpa [mul_div_assoc] using hS_lower
    have h2 : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ a =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          (Real.log (N : ℝ)) ^ a) := by
      ring_nf
    rw [h2]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ a) := Real.exp_le_exp.mpr hExp_le

/-- Milestone transfer: covering height `C S (log S)^(3/2)` gives the
`exp(-c N / (log N)^(3/2))` bound. -/
theorem delta_le_milestone_of_smooth_covering
    (C : ℝ) (S0 : ℕ) (hC : 0 < C)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 / 2 : ℝ)) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) :=
  delta_rate_log_rpow_of_smooth_covering C (3 / 2 : ℝ) S0 hC
    (by norm_num) (by norm_num) hcov

/-- For `x ≥ 4096^2`, `(log x)^4 ≤ x`. -/
lemma log_fourth_le_large {x : ℝ} (hx : (16777216 : ℝ) ≤ x) :
    (Real.log x) ^ 4 ≤ x := by
  have hxpos : 0 < x := by linarith
  have hlogb : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div hxpos.le (by norm_num : (0 : ℝ) < 1 / 8)
    have heq : x ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) = 8 * x ^ (1 / 8 : ℝ) := by
      rw [div_eq_mul_inv]
      have hinv : ((1 : ℝ) / 8)⁻¹ = 8 := by norm_num
      rw [hinv]
      ring
    rw [heq] at h
    exact h
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : (Real.log x) ^ 4 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlog0 hlogb 4
  have h2 : (8 * x ^ (1 / 8 : ℝ)) ^ 4 = 4096 * x ^ (1 / 2 : ℝ) := by
    rw [mul_pow, show (8 : ℝ) ^ 4 = 4096 by norm_num]
    congr 1
    rw [← Real.rpow_natCast (x := x ^ (1 / 8 : ℝ)) (n := 4)]
    rw [← Real.rpow_mul hxpos.le]
    norm_num
  have hxhalf : (4096 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    have hbase : (4096 : ℝ) ^ 2 ≤ x := by
      norm_num
      linarith
    have hpow : ((4096 : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have heq : ((4096 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 4096 := by
      rw [← Real.rpow_natCast (x := (4096 : ℝ)) (n := 2)]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4096)]
      norm_num
    rwa [heq] at hpow
  have h3 : 4096 * x ^ (1 / 2 : ℝ) ≤ x := by
    have hx2 : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_add hxpos (1 / 2 : ℝ) (1 / 2 : ℝ)
      calc
        x = x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := h
    have hmul : 4096 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hxhalf (Real.rpow_nonneg hxpos.le _)
    linarith
  linarith

/-- For `x ≥ 10^10`, `(log x)^5 ≤ x`. -/
lemma log_fifth_le_large {x : ℝ} (hx : (10000000000 : ℝ) ≤ x) :
    (Real.log x) ^ 5 ≤ x := by
  have hxpos : 0 < x := by linarith
  have hlogb : Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
    have h := Real.log_le_rpow_div hxpos.le (by norm_num : (0 : ℝ) < 1 / 10)
    have heq : x ^ (1 / 10 : ℝ) / (1 / 10 : ℝ) = 10 * x ^ (1 / 10 : ℝ) := by
      rw [div_eq_mul_inv]
      have hinv : ((1 : ℝ) / 10)⁻¹ = 10 := by norm_num
      rw [hinv]
      ring
    rw [heq] at h
    exact h
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : (Real.log x) ^ 5 ≤ (10 * x ^ (1 / 10 : ℝ)) ^ 5 :=
    pow_le_pow_left₀ hlog0 hlogb 5
  have h2 : (10 * x ^ (1 / 10 : ℝ)) ^ 5 = 100000 * x ^ (1 / 2 : ℝ) := by
    rw [mul_pow, show (10 : ℝ) ^ 5 = 100000 by norm_num]
    congr 1
    rw [← Real.rpow_natCast (x := x ^ (1 / 10 : ℝ)) (n := 5)]
    rw [← Real.rpow_mul hxpos.le]
    norm_num
  have hxhalf : (100000 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    have hbase : (100000 : ℝ) ^ 2 ≤ x := by norm_num; linarith
    have hpow : ((100000 : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have heq : ((100000 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 100000 := by
      rw [← Real.rpow_natCast (x := (100000 : ℝ)) (n := 2)]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 100000)]
      norm_num
    rwa [heq] at hpow
  have h3 : 100000 * x ^ (1 / 2 : ℝ) ≤ x := by
    have hx2 : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_add hxpos (1 / 2 : ℝ) (1 / 2 : ℝ)
      calc
        x = x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := h
    have hmul : 100000 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hxhalf (Real.rpow_nonneg hxpos.le _)
    linarith
  linarith

/-- `N / (log N)^2 → atTop`. -/
lemma tendsto_nat_div_log_sq_atTop :
    Tendsto (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 2) atTop atTop := by
  have hquot2 : Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) atTop atTop := by
    have h0lim : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero)
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 2 / x := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      positivity
    have hlimGT : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0lim hpos
    have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ 2 / x)⁻¹) atTop atTop :=
      hlimGT.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    field_simp [hxpos.ne', (pow_ne_zero 2 hlogpos.ne')]
  exact hquot2.comp tendsto_natCast_atTop_atTop

/-- Main-shape transfer: covering height
`C * S * log S * (log log S)^3 * (log log log S)^4` gives
`delta(N) ≤ exp(-c N / (log N * (log log N)^4))`. -/
theorem delta_le_main_of_smooth_covering
    (C : ℝ) (S0 : ℕ) (hC : 0 < C)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp
          (-c * (N : ℝ) /
            (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4)) := by
  let c0 : ℝ := 1 / (2 * (C + 1))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le : c0 ≤ 1 := by
    dsimp [c0]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hCc0 : C * c0 ≤ 1 / 2 := by
    dsimp [c0]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hlog2pos : 0 < Real.log 2 / 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  let x : ℕ → ℝ := fun N =>
    c0 * (N : ℝ) /
      ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)
  have hLogLarge : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) := by
    have hN_ge : ∀ᶠ N : ℕ in atTop,
        Real.exp (16777216 : ℝ) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hN_ge] with N hN
    have h := Real.log_le_log (Real.exp_pos (16777216 : ℝ)) hN
    simpa [Real.log_exp] using h
  have hx_ge : ∀ᶠ N : ℕ in atTop,
      c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ x N := by
    filter_upwards [hLogLarge] with N hlogNlarge
    have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hloglogNpos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hgt1 : 1 < Real.log (N : ℝ) := by
        have h3 := Real.exp_one_lt_three
        linarith
      exact Real.log_pos hgt1
    have hm4 : (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) :=
      log_fourth_le_large hlogNlarge
    have hden_le : (Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4 ≤
        (Real.log (N : ℝ)) ^ 2 := by
      calc
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4
            ≤ (Real.log (N : ℝ)) * (Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hm4 hlogNpos.le
        _ = (Real.log (N : ℝ)) ^ 2 := by ring
    have hden_pos : 0 < (Real.log (N : ℝ)) *
        (Real.log (Real.log (N : ℝ))) ^ 4 := by positivity
    have hden_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    have hdiv : c0 * (N : ℝ) / (Real.log (N : ℝ) ^ 2) ≤
        c0 * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    dsimp [x]
    have hleft : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    rw [hleft]
    exact hdiv
  have hx_top : Tendsto x atTop atTop := by
    have hbase : Tendsto (fun N : ℕ =>
        c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc0_pos tendsto_nat_div_log_sq_atTop
    exact Filter.tendsto_atTop_mono' atTop hx_ge hbase
  have hEvent : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) ∧
      3 ≤ N ∧
      (12 : ℝ) ≤ x N ∧
      2 * ((S0 : ℝ) + 2) ≤ x N ∧
      2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2) ≤ x N := by
    filter_upwards [hLogLarge, Filter.eventually_ge_atTop (3 : ℕ),
      hx_top.eventually_ge_atTop (12 : ℝ),
      hx_top.eventually_ge_atTop (2 * ((S0 : ℝ) + 2)),
      hx_top.eventually_ge_atTop
        (2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2))] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEvent
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · exact div_pos (mul_pos hlog2pos hc0_pos) (by norm_num)
  intro N hN
  obtain ⟨hlogNlarge, hN3, hx3, hxS0, hxSbig⟩ := hN0 N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp1_le_logN : Real.exp 1 ≤ Real.log (N : ℝ) := by
    have hem : Real.exp 1 ≤ (16777216 : ℝ) := by
      have := Real.exp_one_lt_three
      norm_num
      linarith
    linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by linarith [Real.exp_one_lt_three]
  have hl2N_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1_le_logN
    simpa using h
  have hl2Npos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hdenN_ge1 : 1 ≤ (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 4 := by
    have hpow : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 4 := by
      exact one_le_pow₀ hl2N_ge1
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
    nlinarith [hlog1, hpow]
  have hdenNpos : 0 < (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 4 := by linarith
  have hx_le_N : x N ≤ (N : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hdenNpos]
    have h1 : c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hc0_le, hNpos]
    have h2 : (N : ℝ) ≤ (N : ℝ) *
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      nlinarith [hdenN_ge1, hNpos]
    linarith
  let S : ℕ := Nat.floor (x N)
  have hSge_half : x N / 2 ≤ (S : ℝ) := by
    have hlt : x N < (S : ℝ) + 1 := Nat.lt_floor_add_one (x N)
    linarith
  have hSpos : 0 < S := by
    have hx3' : (12 : ℝ) ≤ x N := hx3
    have : (1 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast this
  have hSge_S0 : S0 ≤ S := by
    have hreal : (S0 : ℝ) ≤ (S : ℝ) := by
      have : ((S0 : ℝ) + 2) ≤ x N / 2 := by linarith
      linarith
    exact_mod_cast hreal
  have hSge6 : 6 ≤ S := by
    have hx12 : (12 : ℝ) ≤ x N := hx3
    have hreal : (6 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast hreal
  have hSle_x : (S : ℝ) ≤ x N := Nat.floor_le (by positivity : 0 ≤ x N)
  have hSle_N : S ≤ N := by
    have hreal : (S : ℝ) ≤ (N : ℝ) := le_trans hSle_x hx_le_N
    exact_mod_cast hreal
  -- Set `S` large enough for the logarithmic estimates.
  have hS_big : Real.exp (Real.exp (16777216 : ℝ)) ≤ (S : ℝ) := by
    have : Real.exp (Real.exp (16777216 : ℝ)) + 2 ≤ x N / 2 := by linarith
    linarith
  have hlogS_pos : 0 < Real.log (S : ℝ) := by
    have hS_gt1 : 1 < (S : ℝ) := by
      have hExpMpos : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
      have hExpGt1 : (1 : ℝ) < Real.exp (Real.exp (16777216 : ℝ)) := by
        have h := Real.exp_lt_exp.mpr hExpMpos
        simpa using h
      linarith
    exact Real.log_pos hS_gt1
  have hlogS_ge_expM0 : Real.exp (16777216 : ℝ) ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (16777216 : ℝ))) hS_big
    simpa [Real.log_exp] using h
  have hloglogS_ge_M0 : (16777216 : ℝ) ≤ Real.log (Real.log (S : ℝ)) := by
    have hposExp : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
    have h := Real.log_le_log hposExp hlogS_ge_expM0
    simpa [Real.log_exp] using h
  have hloglogS_pos : 0 < Real.log (Real.log (S : ℝ)) := by linarith
  have hlogS_le_logN : Real.log (S : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSpos) (by exact_mod_cast hSle_N)
  have hloglogS_le_loglogN :
      Real.log (Real.log (S : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
    exact Real.log_le_log hlogS_pos hlogS_le_logN
  have hl2S_le_l2Npow :
      (Real.log (Real.log (S : ℝ))) ^ 4 ≤
        (Real.log (Real.log (N : ℝ))) ^ 4 := by
    exact pow_le_pow_left₀ hloglogS_pos.le hloglogS_le_loglogN 4
  have hl3S_pow_bound :
      (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 ≤
        Real.log (Real.log (S : ℝ)) :=
    log_fourth_le_large hloglogS_ge_M0
  have hweightS_le_N :
      (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 ≤
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4 := by
    have hstep : (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 ≤
        (Real.log (S : ℝ)) * (Real.log (Real.log (S : ℝ))) ^ 4 := by
      have hposfac : 0 ≤ (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hl3S_pow_bound hposfac
      calc
        (Real.log (S : ℝ)) *
            (Real.log (Real.log (S : ℝ))) ^ 3 *
            (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4
            ≤ (Real.log (S : ℝ)) *
              (Real.log (Real.log (S : ℝ))) ^ 3 *
              (Real.log (Real.log (S : ℝ))) := this
        _ = (Real.log (S : ℝ)) * (Real.log (Real.log (S : ℝ))) ^ 4 := by ring
    have hstep2 : (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 4 ≤
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4 := by
      exact mul_le_mul hlogS_le_logN hl2S_le_l2Npow (by positivity) hlogNpos.le
    exact le_trans hstep hstep2
  rcases hcov S hSge_S0 with ⟨B, hB1, hBdiv, hBle, hBsum⟩
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hB1 n hn, ?_⟩
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 := hBle n hn
    have hstep2 : C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 ≤
        C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hweightS_le_N hCS
      linarith [show C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4 =
          C * (S : ℝ) * ((Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 4) by ring]
    have hstep3 : C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) ≤
        C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4) := by
      have hCSle : C * (S : ℝ) ≤ C * x N :=
        mul_le_mul_of_nonneg_left hSle_x hC.le
      exact mul_le_mul_of_nonneg_right hCSle (by positivity)
    have hstep4 : C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4) = C * c0 * (N : ℝ) := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hCc0, hNpos.le]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hBsub hBsum
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
    have hmul : (Real.log 2 / 2) * (x N / 2) ≤
        (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hlower : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) ≤
        (Real.log 2 / 2) * (S : ℝ) := by
      have hleft : (Real.log 2 / 2) * (x N / 2) =
          ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
            ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
        dsimp [x]
        field_simp [hdenNpos.ne']
      linarith
    have hEq : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)) := by
      ring
    rw [hEq]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)) :=
      Real.exp_le_exp.mpr hExp_le


/-- Strong transfer from the Q60 first-stage height:
covering height `C * S * log S * (log log S)^2` gives
`delta(N) ≤ exp(-c N / (log N * (log log N)^2))`. -/
theorem delta_le_loglog2_of_smooth_covering
    (C : ℝ) (S0 : ℕ) (hC : 0 < C)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp
          (-c * (N : ℝ) /
            (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2)) := by
  let c0 : ℝ := 1 / (2 * (C + 1))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le : c0 ≤ 1 := by
    dsimp [c0]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hCc0 : C * c0 ≤ 1 / 2 := by
    dsimp [c0]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hlog2pos : 0 < Real.log 2 / 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  let x : ℕ → ℝ := fun N =>
    c0 * (N : ℝ) /
      ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2)
  have hLogLarge : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) := by
    have hN_ge : ∀ᶠ N : ℕ in atTop,
        Real.exp (16777216 : ℝ) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hN_ge] with N hN
    have h := Real.log_le_log (Real.exp_pos (16777216 : ℝ)) hN
    simpa [Real.log_exp] using h
  have hx_ge : ∀ᶠ N : ℕ in atTop,
      c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ x N := by
    filter_upwards [hLogLarge] with N hlogNlarge
    have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hloglogNpos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hgt1 : 1 < Real.log (N : ℝ) := by
        have h3 := Real.exp_one_lt_three
        linarith
      exact Real.log_pos hgt1
    have hl2N_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
      have hexp1_le : Real.exp 1 ≤ Real.log (N : ℝ) := by
        have hem : Real.exp 1 ≤ (16777216 : ℝ) := by
          have := Real.exp_one_lt_three; norm_num; linarith
        linarith
      have h := Real.log_le_log (Real.exp_pos 1) hexp1_le
      simpa using h
    have hm4 : (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) :=
      log_fourth_le_large hlogNlarge
    have hm2 : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ Real.log (N : ℝ) := by
      have hsq : (Real.log (Real.log (N : ℝ))) ^ 2 ≤
          (Real.log (Real.log (N : ℝ))) ^ 4 := by
        have hx0 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 by positivity]
      exact le_trans hsq hm4
    have hden_le : (Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 2 ≤
        (Real.log (N : ℝ)) ^ 2 := by
      calc
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2
            ≤ (Real.log (N : ℝ)) * (Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hm2 hlogNpos.le
        _ = (Real.log (N : ℝ)) ^ 2 := by ring
    have hden_pos : 0 < (Real.log (N : ℝ)) *
        (Real.log (Real.log (N : ℝ))) ^ 2 := by positivity
    have hden_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    have hdiv : c0 * (N : ℝ) / (Real.log (N : ℝ) ^ 2) ≤
        c0 * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    dsimp [x]
    have hleft : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    rw [hleft]
    exact hdiv
  have hx_top : Tendsto x atTop atTop := by
    have hbase : Tendsto (fun N : ℕ =>
        c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc0_pos tendsto_nat_div_log_sq_atTop
    exact Filter.tendsto_atTop_mono' atTop hx_ge hbase
  have hEvent : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) ∧
      3 ≤ N ∧
      (12 : ℝ) ≤ x N ∧
      2 * ((S0 : ℝ) + 2) ≤ x N ∧
      2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2) ≤ x N := by
    filter_upwards [hLogLarge, Filter.eventually_ge_atTop (3 : ℕ),
      hx_top.eventually_ge_atTop (12 : ℝ),
      hx_top.eventually_ge_atTop (2 * ((S0 : ℝ) + 2)),
      hx_top.eventually_ge_atTop
        (2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2))] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEvent
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · exact div_pos (mul_pos hlog2pos hc0_pos) (by norm_num)
  intro N hN
  obtain ⟨hlogNlarge, hN3, hx3, hxS0, hxSbig⟩ := hN0 N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp1_le_logN : Real.exp 1 ≤ Real.log (N : ℝ) := by
    have hem : Real.exp 1 ≤ (16777216 : ℝ) := by
      have := Real.exp_one_lt_three
      norm_num
      linarith
    linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by linarith [Real.exp_one_lt_three]
  have hl2N_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1_le_logN
    simpa using h
  have hl2Npos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hdenN_ge1 : 1 ≤ (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 2 := by
    have hpow : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by
      exact one_le_pow₀ hl2N_ge1
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
    nlinarith [hlog1, hpow]
  have hdenNpos : 0 < (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 2 := by linarith
  have hx_le_N : x N ≤ (N : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hdenNpos]
    have h1 : c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hc0_le, hNpos]
    have h2 : (N : ℝ) ≤ (N : ℝ) *
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
      nlinarith [hdenN_ge1, hNpos]
    linarith
  let S : ℕ := Nat.floor (x N)
  have hSge_half : x N / 2 ≤ (S : ℝ) := by
    have hlt : x N < (S : ℝ) + 1 := Nat.lt_floor_add_one (x N)
    linarith
  have hSpos : 0 < S := by
    have hx3' : (12 : ℝ) ≤ x N := hx3
    have : (1 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast this
  have hSge_S0 : S0 ≤ S := by
    have hreal : (S0 : ℝ) ≤ (S : ℝ) := by
      have : ((S0 : ℝ) + 2) ≤ x N / 2 := by linarith
      linarith
    exact_mod_cast hreal
  have hSge6 : 6 ≤ S := by
    have hx12 : (12 : ℝ) ≤ x N := hx3
    have hreal : (6 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast hreal
  have hSle_x : (S : ℝ) ≤ x N := Nat.floor_le (by positivity : 0 ≤ x N)
  have hSle_N : S ≤ N := by
    have hreal : (S : ℝ) ≤ (N : ℝ) := le_trans hSle_x hx_le_N
    exact_mod_cast hreal
  -- Set `S` large enough for the logarithmic estimates.
  have hS_big : Real.exp (Real.exp (16777216 : ℝ)) ≤ (S : ℝ) := by
    have : Real.exp (Real.exp (16777216 : ℝ)) + 2 ≤ x N / 2 := by linarith
    linarith
  have hlogS_pos : 0 < Real.log (S : ℝ) := by
    have hS_gt1 : 1 < (S : ℝ) := by
      have hExpMpos : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
      have hExpGt1 : (1 : ℝ) < Real.exp (Real.exp (16777216 : ℝ)) := by
        have h := Real.exp_lt_exp.mpr hExpMpos
        simpa using h
      linarith
    exact Real.log_pos hS_gt1
  have hlogS_ge_expM0 : Real.exp (16777216 : ℝ) ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (16777216 : ℝ))) hS_big
    simpa [Real.log_exp] using h
  have hloglogS_ge_M0 : (16777216 : ℝ) ≤ Real.log (Real.log (S : ℝ)) := by
    have hposExp : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
    have h := Real.log_le_log hposExp hlogS_ge_expM0
    simpa [Real.log_exp] using h
  have hloglogS_pos : 0 < Real.log (Real.log (S : ℝ)) := by linarith
  have hlogS_le_logN : Real.log (S : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSpos) (by exact_mod_cast hSle_N)
  have hloglogS_le_loglogN :
      Real.log (Real.log (S : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
    exact Real.log_le_log hlogS_pos hlogS_le_logN
  have hl2S_le_l2Npow :
      (Real.log (Real.log (S : ℝ))) ^ 2 ≤
        (Real.log (Real.log (N : ℝ))) ^ 2 := by
    exact pow_le_pow_left₀ hloglogS_pos.le hloglogS_le_loglogN 2
  have hweightS_le_N :
      (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2 ≤
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
    exact mul_le_mul hlogS_le_logN hl2S_le_l2Npow (by positivity) hlogNpos.le
  rcases hcov S hSge_S0 with ⟨B, hB1, hBdiv, hBle, hBsum⟩
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hB1 n hn, ?_⟩
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2 := hBle n hn
    have hstep2 : C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2 ≤
        C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hweightS_le_N hCS
      nlinarith [h, show C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2 =
          C * (S : ℝ) * ((Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 2) by ring,
        show C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) =
          C * (S : ℝ) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 2) by ring]
    have hstep3 : C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) ≤
        C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 2) := by
      have hCSle : C * (S : ℝ) ≤ C * x N :=
        mul_le_mul_of_nonneg_left hSle_x hC.le
      exact mul_le_mul_of_nonneg_right hCSle (by positivity)
    have hstep4 : C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 2) = C * c0 * (N : ℝ) := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hCc0, hNpos.le]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hBsub hBsum
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
    have hmul : (Real.log 2 / 2) * (x N / 2) ≤
        (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hlower : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) ≤
        (Real.log 2 / 2) * (S : ℝ) := by
      have hleft : (Real.log 2 / 2) * (x N / 2) =
          ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
            ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) := by
        dsimp [x]
        field_simp [hdenNpos.ne']
      linarith
    have hEq : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2) =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2)) := by
      ring
    rw [hEq]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 2)) :=
      Real.exp_le_exp.mpr hExp_le



/-- Exponent-5-height transfer: covering height
`C * S * log S * (log log S)^3 * (log log log S)^5` still gives
`delta(N) ≤ exp(-c N / (log N * (log log N)^4))`. -/
theorem delta_le_main_of_smooth_covering_fifth
    (C : ℝ) (S0 : ℕ) (hC : 0 < C)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp
          (-c * (N : ℝ) /
            (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 4)) := by
  let c0 : ℝ := 1 / (2 * (C + 1))
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hc0_le : c0 ≤ 1 := by
    dsimp [c0]
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hCc0 : C * c0 ≤ 1 / 2 := by
    dsimp [c0]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))]
    linarith
  have hlog2pos : 0 < Real.log 2 / 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  let x : ℕ → ℝ := fun N =>
    c0 * (N : ℝ) /
      ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)
  have hLogLarge : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) := by
    have hN_ge : ∀ᶠ N : ℕ in atTop,
        Real.exp (16777216 : ℝ) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hN_ge] with N hN
    have h := Real.log_le_log (Real.exp_pos (16777216 : ℝ)) hN
    simpa [Real.log_exp] using h
  have hx_ge : ∀ᶠ N : ℕ in atTop,
      c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ x N := by
    filter_upwards [hLogLarge] with N hlogNlarge
    have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
    have hloglogNpos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hgt1 : 1 < Real.log (N : ℝ) := by
        have h3 := Real.exp_one_lt_three
        linarith
      exact Real.log_pos hgt1
    have hm4 : (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) :=
      log_fourth_le_large hlogNlarge
    have hden_le : (Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4 ≤
        (Real.log (N : ℝ)) ^ 2 := by
      calc
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4
            ≤ (Real.log (N : ℝ)) * (Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hm4 hlogNpos.le
        _ = (Real.log (N : ℝ)) ^ 2 := by ring
    have hden_pos : 0 < (Real.log (N : ℝ)) *
        (Real.log (Real.log (N : ℝ))) ^ 4 := by positivity
    have hden_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    have hdiv : c0 * (N : ℝ) / (Real.log (N : ℝ) ^ 2) ≤
        c0 * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    dsimp [x]
    have hleft : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    rw [hleft]
    exact hdiv
  have hx_top : Tendsto x atTop atTop := by
    have hbase : Tendsto (fun N : ℕ =>
        c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc0_pos tendsto_nat_div_log_sq_atTop
    exact Filter.tendsto_atTop_mono' atTop hx_ge hbase
  have hEvent : ∀ᶠ N : ℕ in atTop,
      (16777216 : ℝ) ≤ Real.log (N : ℝ) ∧
      3 ≤ N ∧
      (12 : ℝ) ≤ x N ∧
      2 * ((S0 : ℝ) + 2) ≤ x N ∧
      2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2) ≤ x N ∧
      2 * (Real.exp (Real.exp (10000000000 : ℝ)) + 2) ≤ x N := by
    filter_upwards [hLogLarge, Filter.eventually_ge_atTop (3 : ℕ),
      hx_top.eventually_ge_atTop (12 : ℝ),
      hx_top.eventually_ge_atTop (2 * ((S0 : ℝ) + 2)),
      hx_top.eventually_ge_atTop
        (2 * (Real.exp (Real.exp (16777216 : ℝ)) + 2)),
      hx_top.eventually_ge_atTop
        (2 * (Real.exp (Real.exp (10000000000 : ℝ)) + 2))] with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEvent
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · exact div_pos (mul_pos hlog2pos hc0_pos) (by norm_num)
  intro N hN
  obtain ⟨hlogNlarge, hN3, hx3, hxS0, hxSbig, hxSbig5⟩ := hN0 N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp1_le_logN : Real.exp 1 ≤ Real.log (N : ℝ) := by
    have hem : Real.exp 1 ≤ (16777216 : ℝ) := by
      have := Real.exp_one_lt_three
      norm_num
      linarith
    linarith
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by linarith [Real.exp_one_lt_three]
  have hl2N_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1_le_logN
    simpa using h
  have hl2Npos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hdenN_ge1 : 1 ≤ (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 4 := by
    have hpow : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 4 := by
      exact one_le_pow₀ hl2N_ge1
    have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
    nlinarith [hlog1, hpow]
  have hdenNpos : 0 < (Real.log (N : ℝ)) *
      (Real.log (Real.log (N : ℝ))) ^ 4 := by linarith
  have hx_le_N : x N ≤ (N : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hdenNpos]
    have h1 : c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hc0_le, hNpos]
    have h2 : (N : ℝ) ≤ (N : ℝ) *
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      nlinarith [hdenN_ge1, hNpos]
    linarith
  let S : ℕ := Nat.floor (x N)
  have hSge_half : x N / 2 ≤ (S : ℝ) := by
    have hlt : x N < (S : ℝ) + 1 := Nat.lt_floor_add_one (x N)
    linarith
  have hSpos : 0 < S := by
    have hx3' : (12 : ℝ) ≤ x N := hx3
    have : (1 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast this
  have hSge_S0 : S0 ≤ S := by
    have hreal : (S0 : ℝ) ≤ (S : ℝ) := by
      have : ((S0 : ℝ) + 2) ≤ x N / 2 := by linarith
      linarith
    exact_mod_cast hreal
  have hSge6 : 6 ≤ S := by
    have hx12 : (12 : ℝ) ≤ x N := hx3
    have hreal : (6 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast hreal
  have hSle_x : (S : ℝ) ≤ x N := Nat.floor_le (by positivity : 0 ≤ x N)
  have hSle_N : S ≤ N := by
    have hreal : (S : ℝ) ≤ (N : ℝ) := le_trans hSle_x hx_le_N
    exact_mod_cast hreal
  -- Set `S` large enough for the logarithmic estimates.
  have hS_big : Real.exp (Real.exp (16777216 : ℝ)) ≤ (S : ℝ) := by
    have : Real.exp (Real.exp (16777216 : ℝ)) + 2 ≤ x N / 2 := by linarith
    linarith
  have hlogS_pos : 0 < Real.log (S : ℝ) := by
    have hS_gt1 : 1 < (S : ℝ) := by
      have hExpMpos : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
      have hExpGt1 : (1 : ℝ) < Real.exp (Real.exp (16777216 : ℝ)) := by
        have h := Real.exp_lt_exp.mpr hExpMpos
        simpa using h
      linarith
    exact Real.log_pos hS_gt1
  have hlogS_ge_expM0 : Real.exp (16777216 : ℝ) ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp (16777216 : ℝ))) hS_big
    simpa [Real.log_exp] using h
  have hloglogS_ge_M0 : (16777216 : ℝ) ≤ Real.log (Real.log (S : ℝ)) := by
    have hposExp : 0 < Real.exp (16777216 : ℝ) := Real.exp_pos _
    have h := Real.log_le_log hposExp hlogS_ge_expM0
    simpa [Real.log_exp] using h
  have hloglogS_pos : 0 < Real.log (Real.log (S : ℝ)) := by linarith
  have hlogS_le_logN : Real.log (S : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSpos) (by exact_mod_cast hSle_N)
  have hloglogS_le_loglogN :
      Real.log (Real.log (S : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
    exact Real.log_le_log hlogS_pos hlogS_le_logN
  have hl2S_le_l2Npow :
      (Real.log (Real.log (S : ℝ))) ^ 4 ≤
        (Real.log (Real.log (N : ℝ))) ^ 4 := by
    exact pow_le_pow_left₀ hloglogS_pos.le hloglogS_le_loglogN 4
  have hloglogS_ge_big : (10000000000 : ℝ) ≤ Real.log (Real.log (S : ℝ)) := by
    have hExpBig : Real.exp (Real.exp (10000000000 : ℝ)) ≤ (S : ℝ) := by
      have hT : 2 * (Real.exp (Real.exp (10000000000 : ℝ)) + 2) ≤ x N := by
        -- re-derive S lower bound from a stronger event included below
        exact hxSbig5
      linarith [hSge_half]
    have hlogSbig : Real.exp (10000000000 : ℝ) ≤ Real.log (S : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos (Real.exp (10000000000 : ℝ))) hExpBig
      simpa [Real.log_exp] using h1
    have h2 := Real.log_le_log (Real.exp_pos (10000000000 : ℝ)) hlogSbig
    simpa [Real.log_exp] using h2
  have hl3S_pow_bound :
      (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 ≤
        Real.log (Real.log (S : ℝ)) :=
    log_fifth_le_large hloglogS_ge_big
  have hweightS_le_N :
      (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 ≤
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4 := by
    have hstep : (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 ≤
        (Real.log (S : ℝ)) * (Real.log (Real.log (S : ℝ))) ^ 4 := by
      have hposfac : 0 ≤ (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hl3S_pow_bound hposfac
      calc
        (Real.log (S : ℝ)) *
            (Real.log (Real.log (S : ℝ))) ^ 3 *
            (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5
            ≤ (Real.log (S : ℝ)) *
              (Real.log (Real.log (S : ℝ))) ^ 3 *
              (Real.log (Real.log (S : ℝ))) := this
        _ = (Real.log (S : ℝ)) * (Real.log (Real.log (S : ℝ))) ^ 4 := by ring
    have hstep2 : (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 4 ≤
        (Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4 := by
      exact mul_le_mul hlogS_le_logN hl2S_le_l2Npow (by positivity) hlogNpos.le
    exact le_trans hstep hstep2
  rcases hcov S hSge_S0 with ⟨B, hB1, hBdiv, hBle, hBsum⟩
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hB1 n hn, ?_⟩
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 := hBle n hn
    have hstep2 : C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 ≤
        C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hweightS_le_N hCS
      linarith [show C * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5 =
          C * (S : ℝ) * ((Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ 3 *
          (Real.log (Real.log (Real.log (S : ℝ)))) ^ 5) by ring]
    have hstep3 : C * (S : ℝ) *
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) ≤
        C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4) := by
      have hCSle : C * (S : ℝ) ≤ C * x N :=
        mul_le_mul_of_nonneg_left hSle_x hC.le
      exact mul_le_mul_of_nonneg_right hCSle (by positivity)
    have hstep4 : C * (x N) * ((Real.log (N : ℝ)) *
          (Real.log (Real.log (N : ℝ))) ^ 4) = C * c0 * (N : ℝ) := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hCc0, hNpos.le]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hBsub hBsum
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
    have hmul : (Real.log 2 / 2) * (x N / 2) ≤
        (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hlower : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) ≤
        (Real.log 2 / 2) * (S : ℝ) := by
      have hleft : (Real.log 2 / 2) * (x N / 2) =
          ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
            ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) := by
        dsimp [x]
        field_simp [hdenNpos.ne']
      linarith
    have hEq : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4) =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)) := by
      ring
    rw [hEq]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        ((Real.log (N : ℝ)) * (Real.log (Real.log (N : ℝ))) ^ 4)) :=
      Real.exp_le_exp.mpr hExp_le


end Erdos311Transfer

namespace Erdos311StrongLoglog2

open scoped BigOperators
open Erdos311AssemblyGlobal

/-- Stronger unconditional target: rate with denominator `log N * (log log N)^2`
(since for large `N`, `(log log N)^2 ≤ (log log N)^4`). -/
theorem delta_le_loglog2 :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧ ∀ N : ℕ, N0 ≤ N →
      Erdos311.delta N ≤ Real.exp
        (-c * (N : ℝ) /
          (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ))) := by
  classical
  let R0 : ℕ := Nat.ceil (Real.exp 1000)
  have hAF : ∀ r : ℕ, R0 ≤ r → Erdos311BootstrapEndgame.ArbitraryFractionAt r := by
    intro r hr
    have hre : Real.exp 1000 ≤ (r : ℝ) := by
      have h1 : Real.exp 1000 ≤ (R0 : ℝ) := Nat.le_ceil _
      have h2 : (R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      exact le_trans h1 h2
    intro a h1 h2
    obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ :=
      Erdos311Bootstrap.arbitraryFractionAt_baseOracle_endpoint hre a h1 h2
    refine ⟨B, hB2, hBdiv, ?_, hBsum⟩
    intro n hn
    have h := hBle n hn
    dsimp [Erdos311BootstrapEndgame.H, Erdos311DirectOracle.W] at h ⊢
    exact h
  obtain ⟨S0, hS0⟩ :=
    Erdos311BootstrapEndgame.exists_residuePool_of_arbitraryFraction hAF
  let S1 : ℕ := max S0 (max (Nat.ceil (Real.exp 1000))
    (Nat.ceil (Real.exp (Real.exp 101))))
  have hcov : ∀ S : ℕ, S1 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ (404000 : ℝ) * (S : ℝ) *
          (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ (2 : ℕ)) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ)) := by
    intro S hS
    have hS0le : S0 ≤ S := le_trans (le_max_left _ _) hS
    obtain ⟨r, hrR0, hr3, hLgt, hr_le, hRP, hHpos, hHleS⟩ := hS0 S hS0le
    have hS_ge_exp1000 : Real.exp 1000 ≤ (S : ℝ) := by
      have hleS1 : Nat.ceil (Real.exp 1000) ≤ S := by
        have h1 : Nat.ceil (Real.exp 1000) ≤
            max (Nat.ceil (Real.exp 1000)) (Nat.ceil (Real.exp (Real.exp 101))) :=
          le_max_left _ _
        have h2 : max (Nat.ceil (Real.exp 1000)) (Nat.ceil (Real.exp (Real.exp 101))) ≤ S1 :=
          le_max_right _ _
        exact le_trans h1 (le_trans h2 hS)
      have hceil : Real.exp 1000 ≤ (Nat.ceil (Real.exp 1000) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (Real.exp 1000) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hleS1
      exact le_trans hceil hcast
    have hS_ge_exp_exp101 : Real.exp (Real.exp 101) ≤ (S : ℝ) := by
      have hleS1 : Nat.ceil (Real.exp (Real.exp 101)) ≤ S := by
        have h1 : Nat.ceil (Real.exp (Real.exp 101)) ≤
            max (Nat.ceil (Real.exp 1000)) (Nat.ceil (Real.exp (Real.exp 101))) :=
          le_max_right _ _
        have h2 : max (Nat.ceil (Real.exp 1000)) (Nat.ceil (Real.exp (Real.exp 101))) ≤ S1 :=
          le_max_right _ _
        exact le_trans h1 (le_trans h2 hS)
      have hceil : Real.exp (Real.exp 101) ≤
          (Nat.ceil (Real.exp (Real.exp 101)) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (Real.exp (Real.exp 101)) : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast hleS1
      exact le_trans hceil hcast
    have hSposR : (0 : ℝ) < (S : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos 1000) hS_ge_exp1000
    have hlogS_pos : 0 < Real.log (S : ℝ) :=
      Real.log_pos (by
        have h2 : (1 : ℝ) < Real.exp 1000 := by
          have := Real.add_one_le_exp 1000
          linarith
        exact lt_of_lt_of_le h2 hS_ge_exp1000)
    have hlogS_ge_exp101 : Real.exp 101 ≤ Real.log (S : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp 101)) hS_ge_exp_exp101
      rwa [Real.log_exp] at h
    have hlogS_ge101 : (101 : ℝ) ≤ Real.log (S : ℝ) := by
      have h := Real.add_one_le_exp 101
      linarith
    have hloglogS_pos : 0 < Real.log (Real.log (S : ℝ)) :=
      Real.log_pos (by linarith)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have hR0pos : (0 : ℝ) < (R0 : ℝ) := by
        dsimp [R0]
        exact lt_of_lt_of_le (Real.exp_pos 1000) (Nat.le_ceil _)
      have hcast : (R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR0
      linarith
    have hr_le_sq : (r : ℝ) ≤ (Real.log (S : ℝ)) ^ 2 := by
      have hmul : (101 : ℝ) * Real.log (S : ℝ) ≤
          Real.log (S : ℝ) * Real.log (S : ℝ) := by
        have hx := hlogS_ge101
        nlinarith
      nlinarith [hr_le]
    have hlogr_le : Real.log (r : ℝ) ≤
        2 * Real.log (Real.log (S : ℝ)) := by
      have hlog := Real.log_le_log hr_pos hr_le_sq
      have hsq : Real.log ((Real.log (S : ℝ)) ^ 2) =
          2 * Real.log (Real.log (S : ℝ)) := by
        rw [sq, Real.log_mul hlogS_pos.ne' hlogS_pos.ne']
        ring
      rw [hsq] at hlog
      exact hlog
    have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) := by
      -- r ≥ 1000
      have h1000 : (1000 : ℝ) ≤ (r : ℝ) := by
        have h1 : (1000 : ℝ) ≤ Real.exp 1000 := by
          have := Real.add_one_le_exp 1000
          linarith
        have h2 : Real.exp 1000 ≤ (r : ℝ) := by
          have hc : Real.exp 1000 ≤ (R0 : ℝ) := Nat.le_ceil _
          have hrr : (R0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR0
          linarith
        linarith
      exact Real.log_nonneg (by linarith)
    have hlogr_sq_le : (Real.log (r : ℝ)) ^ 2 ≤
        4 * (Real.log (Real.log (S : ℝ))) ^ 2 := by
      have hpow := pow_le_pow_left₀ hlogr_nonneg hlogr_le 2
      nlinarith
    have hH_real : (Erdos311BootstrapEndgame.H r : ℝ) ≤
        404000 * (Real.log (S : ℝ)) *
          (Real.log (Real.log (S : ℝ))) ^ (2 : ℕ) := by
      dsimp [Erdos311BootstrapEndgame.H]
      have hfloor : ((Nat.floor (1000 * (Real.log (r : ℝ)) ^ 2) : ℕ) : ℝ) ≤
          1000 * (Real.log (r : ℝ)) ^ 2 :=
        Nat.floor_le (by positivity)
      have hr_cast : (r : ℝ) ≤ 101 * Real.log (S : ℝ) := hr_le
      calc
        ((r * Nat.floor (1000 * (Real.log (r : ℝ)) ^ 2) : ℕ) : ℝ)
            = (r : ℝ) * ((Nat.floor (1000 * (Real.log (r : ℝ)) ^ 2) : ℕ) : ℝ) := by
                push_cast; rfl
        _ ≤ (r : ℝ) * (1000 * (Real.log (r : ℝ)) ^ 2) := by
              exact mul_le_mul_of_nonneg_left hfloor (le_of_lt hr_pos)
        _ ≤ (101 * Real.log (S : ℝ)) *
              (1000 * (4 * (Real.log (Real.log (S : ℝ))) ^ 2)) := by
              have h1 : (r : ℝ) * (1000 * (Real.log (r : ℝ)) ^ 2) ≤
                  (101 * Real.log (S : ℝ)) *
                    (1000 * (4 * (Real.log (Real.log (S : ℝ))) ^ 2)) := by
                apply mul_le_mul hr_cast ?_ (by positivity) (by positivity)
                nlinarith [hlogr_sq_le]
              exact h1
        _ = 404000 * Real.log (S : ℝ) *
              (Real.log (Real.log (S : ℝ))) ^ (2 : ℕ) := by ring
    have hO := Erdos311ResiduePool.poolOracle_of_residuePool hRP hS_ge_exp1000
      hHpos hHleS
    have hcostEq : Erdos311AssemblyGlobal.totalCost S
        (Erdos311ResiduePool.newCost S) =
        Erdos311NewCost.totalCost S (Erdos311NewCost.newCostAll S) := by
      unfold Erdos311AssemblyGlobal.totalCost Erdos311AssemblyGlobal.primeCost
        Erdos311NewCost.totalCost Erdos311NewCost.primeCost
        Erdos311ResiduePool.newCost Erdos311NewCost.newCostAll
      rfl
    have hcost3 : Erdos311AssemblyGlobal.totalCost S
        (Erdos311ResiduePool.newCost S) < 3 / 2 := by
      rw [hcostEq]
      exact Erdos311NewCost.totalCost_newCostAll_lt_three_halves hS_ge_exp1000
    let L : ℕ := Nat.lcmUpto S
    have hSge6 : 6 ≤ S := by
      have h1001 : (1001 : ℝ) ≤ (S : ℝ) := by
        have h := Real.add_one_le_exp 1000
        linarith
      have h6R : (6 : ℝ) ≤ (S : ℝ) := by linarith
      exact_mod_cast h6R
    have h6dvd : 6 ∣ L := by
      dsimp [L]
      exact Erdos311AssemblyGlobal.lcmUpto_dvd_of_le (S := S) (k := 6)
        (by norm_num) hSge6
    have hLge6 : 6 ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos S) h6dvd
    have hslo : (L : ℝ) / 2 < ((L - 1 : ℕ) : ℝ) := by
      have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L)]
        norm_num
      rw [hsub]
      have : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge6
      linarith
    have hshi : L - 1 < L := by omega
    obtain ⟨B, hB2, hBdiv, hBle, hBsumNat⟩ :=
      Erdos311Bootstrap.poolOracle_assembly_target hO hcost3 hslo hshi
    refine ⟨B, ?_, hBdiv, ?_, ?_⟩
    · intro n hn
      have := hB2 n hn
      omega
    · intro n hn
      have hnc : (n : ℝ) ≤ (S : ℝ) *
          (Erdos311BootstrapEndgame.H r : ℝ) := by
        exact_mod_cast hBle n hn
      calc
        (n : ℝ) ≤ (S : ℝ) * (Erdos311BootstrapEndgame.H r : ℝ) := hnc
        _ ≤ (S : ℝ) * (404000 * Real.log (S : ℝ) *
              (Real.log (Real.log (S : ℝ))) ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hH_real (le_of_lt hSposR)
        _ = (404000 : ℝ) * (S : ℝ) * Real.log (S : ℝ) *
              (Real.log (Real.log (S : ℝ))) ^ (2 : ℕ) := by ring
    · have hnpos : ∀ n ∈ B, 0 < n := by
        intro n hn
        have := hB2 n hn
        omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lcmUpto_pos S
      have hsumNatCast : ((∑ n ∈ B, L / n : ℕ) : ℝ) = ((L - 1 : ℕ) : ℝ) := by
        exact_mod_cast hBsumNat
      have hsumRealL : (∑ n ∈ B, (L : ℝ) / (n : ℝ)) = (L : ℝ) - 1 := by
        have hterm : ∀ n ∈ B, (L : ℝ) / (n : ℝ) = ((L / n : ℕ) : ℝ) := by
          intro n hn
          have hnne : (n : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (hnpos n hn))
          exact (Nat.cast_div (hBdiv n hn) hnne).symm
        calc
          (∑ n ∈ B, (L : ℝ) / (n : ℝ))
              = ∑ n ∈ B, ((L / n : ℕ) : ℝ) := by
                  exact Finset.sum_congr rfl hterm
          _ = ((∑ n ∈ B, L / n : ℕ) : ℝ) := by rw [Nat.cast_sum]
          _ = ((L - 1 : ℕ) : ℝ) := hsumNatCast
          _ = (L : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ L)]
                norm_num
      have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
      calc
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ))
            = ∑ n ∈ B, ((L : ℝ) / (n : ℝ)) / (L : ℝ) := by
                apply Finset.sum_congr rfl
                intro n hn
                have hnne : (n : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.ne_of_gt (hnpos n hn))
                field_simp [hLne, hnne]
        _ = (∑ n ∈ B, (L : ℝ) / (n : ℝ)) / (L : ℝ) := by
              rw [Finset.sum_div]
        _ = ((L : ℝ) - 1) / (L : ℝ) := by rw [hsumRealL]
        _ = 1 - 1 / (L : ℝ) := by field_simp [hLne]
        _ = 1 - 1 / (Nat.lcmUpto S : ℝ) := by dsimp [L]
  exact Erdos311Transfer.delta_le_loglog2_of_smooth_covering
    (404000 : ℝ) S1 (by norm_num) hcov

end Erdos311StrongLoglog2


/-!
# Deep residue-pool iteration (general height recursion)

This file develops a height-generic form of the bootstrap of the previous sections.  Given an arbitrary-fraction height `H`,
one application of the residue-pool assembly lowers it to
`nextH H S = S * H (ceil (200 * log S))`.  Iterating `k` times gives an
arbitrary-fraction theorem at height `iterH k H0`, with explicit polynomial
in iterated logs.  The base `H0 r = r * W r` is supplied by the base assembly.
-/

set_option linter.style.haveILetI false
set_option linter.unusedTactic false

open scoped BigOperators
open Finset

namespace Erdos311DeepRec

/-- Generic arbitrary-fraction statement at scale `r`, with denominators
bounded by `H r`. -/
def AFH (H : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ a : ℕ, Nat.lcmUpto r < 2 * a → a ≤ Nat.lcmUpto r →
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto r) ∧
      (∀ n ∈ B, n ≤ H r) ∧
      (∑ n ∈ B, (Nat.lcmUpto r : ℝ) / (n : ℝ)) = (a : ℝ)

/-- Generic residue-pool bridge: any arbitrary-fraction representation at
remainder scale `r` with denominator bound `H r` produces a residue pool of
cofactor bound `H r` for every scale `S` with `2*S < lcm(1,...,r)`. -/
lemma AFH_to_residuePool {H : ℕ → ℕ} {r S : ℕ}
    (hr3 : 3 ≤ r) (hHge : r ≤ H r)
    (hAF : AFH H r) (hLgt : 2 * S < Nat.lcmUpto r) :
    Erdos311ResiduePool.ResiduePool (H r) S := by
  classical
  intro p ρ hp hpD hpS
  have hrp : r < p := lt_of_le_of_lt hHge hpD
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let L : ℕ := Nat.lcmUpto r
  have hLpos : 0 < L := Nat.lcmUpto_pos r
  have hLgt' : 2 * S < L := by simpa [L] using hLgt
  have hp_not_dvd_L : ¬ p ∣ L := by
    simpa [L] using
      (Erdos311ResiduePool.Erdos311BootstrapEndgame.not_prime_dvd_lcmUpto_of_lt hp hrp)
  have hLz : (L : ZMod p) ≠ 0 := by
    intro hz
    exact hp_not_dvd_L ((ZMod.natCast_eq_zero_iff L p).mp hz)
  let lo : ℕ := L / 2 + 1
  let hi : ℕ := L
  have hlen : p ≤ hi - lo + 1 := by
    dsimp [lo, hi]
    omega
  have hlolehi : lo ≤ hi := by dsimp [lo, hi]; omega
  let z : ZMod p := (L : ZMod p) * ρ
  obtain ⟨a, ha_lo, ha_le, _, ha_res⟩ :=
    Erdos311LocalPool.exists_nat_rep_Icc_zmod p lo hi hp.pos hlolehi hlen z
  have ha_gt_half : L < 2 * a := by
    dsimp [lo] at ha_lo
    omega
  have ha_le_L : a ≤ L := by simpa [hi] using ha_le
  obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ := hAF a ha_gt_half ha_le_L
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => lt_of_lt_of_le (by norm_num) (hB2 b hb)
  have hBsum_nat : (∑ b ∈ B, L / b) = a := by
    have hreal : ((∑ b ∈ B, L / b : ℕ) : ℝ) = (a : ℝ) := by
      rw [Nat.cast_sum]
      calc
        (∑ b ∈ B, ((L / b : ℕ) : ℝ))
            = ∑ b ∈ B, (L : ℝ) / (b : ℝ) := by
              apply Finset.sum_congr rfl
              intro b hb
              have hbne : (b : ℝ) ≠ 0 := by
                exact_mod_cast (Nat.ne_of_gt (hBpos b hb))
              have hbdvd : b ∣ L := by
                have := hBdiv b hb
                simpa [L] using this
              rw [Nat.cast_div hbdvd hbne]
        _ = (a : ℝ) := by simpa [L] using hBsum
    exact_mod_cast hreal
  have hBz : ∀ b ∈ B, (b : ZMod p) ≠ 0 := by
    intro b hb hzero
    have hdvd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hzero
    have hbdvd : b ∣ L := by
      have := hBdiv b hb
      simpa [L] using this
    exact hp_not_dvd_L (dvd_trans hdvd hbdvd)
  have hsum_inv : (∑ b ∈ B, ((b : ZMod p)⁻¹)) = ρ := by
    have hcast_nat : (∑ b ∈ B, ((L / b : ℕ) : ZMod p)) = (a : ZMod p) := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hBsum_nat
      rwa [Nat.cast_sum] at h
    have hstep : (∑ b ∈ B, ((L / b : ℕ) : ZMod p)) =
        (L : ZMod p) * (∑ b ∈ B, ((b : ZMod p)⁻¹)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      have hbdvd : b ∣ L := by
        have := hBdiv b hb
        simpa [L] using this
      have hbz := hBz b hb
      have hdivcast : ((L / b : ℕ) : ZMod p) = (L : ZMod p) / (b : ZMod p) := by
        exact Nat.cast_div hbdvd hbz
      rw [hdivcast, div_eq_mul_inv]
    have hLsum : (L : ZMod p) * (∑ b ∈ B, ((b : ZMod p)⁻¹)) = z := by
      rw [← hstep]
      exact hcast_nat.trans ha_res
    have := congrArg (fun x : ZMod p => (L : ZMod p)⁻¹ * x) hLsum
    simpa [z, ← mul_assoc, hLz] using this
  refine ⟨B, ?_, hsum_inv, ?_⟩
  · intro b hb
    exact ⟨by have := hB2 b hb; omega, hBle b hb⟩
  · have hBsumR : (∑ b ∈ B, (L : ℝ) / (b : ℝ)) = (a : ℝ) := by
      simpa [L] using hBsum
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hcost : (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) = (a : ℝ) / (L : ℝ) := by
      have hterm : ∀ b ∈ B, (1 : ℝ) / (b : ℝ) =
          ((L : ℝ) / (b : ℝ)) / (L : ℝ) := by
        intro b hb
        have hbne : (b : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (hBpos b hb))
        field_simp [hLposR.ne', hbne]
      calc
        (∑ b ∈ B, (1 : ℝ) / (b : ℝ))
            = ∑ b ∈ B, ((L : ℝ) / (b : ℝ)) / (L : ℝ) :=
              Finset.sum_congr rfl hterm
        _ = (∑ b ∈ B, (L : ℝ) / (b : ℝ)) / (L : ℝ) := by rw [Finset.sum_div]
        _ = (a : ℝ) / (L : ℝ) := by rw [hBsumR]
    have haL : (a : ℝ) ≤ (L : ℝ) := by exact_mod_cast ha_le_L
    calc
      (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) = (a : ℝ) / (L : ℝ) := hcost
      _ ≤ (L : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right haL hLposR.le
      _ = 1 := by field_simp [hLposR.ne']

end Erdos311DeepRec

namespace Erdos311DeepRec

lemma lcmUpto_dvd_of_le_local {k S : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S) :
    k ∣ Nat.lcmUpto S := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (s := Finset.Icc 1 S) (f := id)
    (b := k) (by simp [hk1, hkS])

/-- Scale choice used in the height recursion. -/
noncomputable def rho (S : ℕ) : ℕ := Nat.ceil (200 * Real.log (S : ℝ))

/-- One-step height transformation. -/
noncomputable def nextH (H : ℕ → ℕ) (S : ℕ) : ℕ := S * H (rho S)

lemma AFH_nextH {H : ℕ → ℕ} {R S0 : ℕ}
    (hAF : ∀ r, R ≤ r → AFH H r)
    (hR : ∀ S, S0 ≤ S → R ≤ rho S)
    (hr3 : ∀ S, S0 ≤ S → 3 ≤ rho S)
    (hHge : ∀ r, R ≤ r → r ≤ H r)
    (hHpos : ∀ r, R ≤ r → 0 < H r)
    (hLgt : ∀ S, S0 ≤ S → 2 * S < Nat.lcmUpto (rho S))
    (hSexp : ∀ S, S0 ≤ S → Real.exp 1000 ≤ (S : ℝ))
    (hHle : ∀ S, S0 ≤ S → H (rho S) ≤ S) :
    ∀ S, S0 ≤ S → AFH (nextH H) S := by
  classical
  intro S hS a hgt hle
  let r : ℕ := rho S
  let D : ℕ := H r
  have hRr : R ≤ r := hR S hS
  have hDpos : 0 < D := hHpos r hRr
  have hDle : D ≤ S := hHle S hS
  have hnext_eq : nextH H S = S * D := rfl
  have hSge6 : 6 ≤ S := by
    have h1001 : (1001 : ℝ) ≤ (S : ℝ) := by
      have h := Real.add_one_le_exp 1000
      linarith [hSexp S hS]
    have h6R : (6 : ℝ) ≤ (S : ℝ) := by linarith
    exact_mod_cast h6R
  have hBbound : ∀ n ∈ ({2, 3, 6} : Finset ℕ), n ≤ nextH H S := by
    intro n hn
    have hD1 : 1 ≤ D := hDpos
    have hn6 : n ≤ 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
    have h6le : 6 ≤ S * D := by nlinarith
    have : n ≤ S * D := le_trans hn6 h6le
    simpa [nextH, hnext_eq] using this
  rcases lt_or_eq_of_le hle with ha_lt | ha_eq
  · -- strict endpoint: use the pool oracle
    have hres : Erdos311ResiduePool.ResiduePool D S :=
      AFH_to_residuePool (hr3 S hS) (hHge r hRr) (hAF r hRr) (hLgt S hS)
    have hO := Erdos311ResiduePool.poolOracle_of_residuePool (S := S) (D := D)
      hres (hSexp S hS) hDpos hDle
    have hcostEq : Erdos311AssemblyGlobal.totalCost S (Erdos311ResiduePool.newCost S)
        = Erdos311ResiduePool.Erdos311NewCost.totalCost S
            (Erdos311ResiduePool.Erdos311NewCost.newCostAll S) := by
      unfold Erdos311AssemblyGlobal.totalCost Erdos311AssemblyGlobal.primeCost
        Erdos311ResiduePool.Erdos311NewCost.totalCost
        Erdos311ResiduePool.Erdos311NewCost.primeCost
        Erdos311ResiduePool.newCost Erdos311ResiduePool.Erdos311NewCost.newCostAll
      rfl
    have hcost : Erdos311AssemblyGlobal.totalCost S (Erdos311ResiduePool.newCost S) < 3 / 2 := by
      rw [hcostEq]
      exact Erdos311ResiduePool.Erdos311NewCost.totalCost_newCostAll_lt_three_halves (hSexp S hS)
    let L : ℕ := Nat.lcmUpto S
    have hslo : (L : ℝ) / 2 < (a : ℝ) := by
      have h : (L : ℝ) < 2 * (a : ℝ) := by exact_mod_cast hgt
      linarith
    have hshi : a < L := by
      dsimp [L]
      exact ha_lt
    obtain ⟨B, hB2, hBdiv, hBle, hBsumNat⟩ :=
      Erdos311Bootstrap.poolOracle_assembly_target hO hcost hslo hshi
    have hBsumReal : (∑ n ∈ B, (Nat.lcmUpto S : ℝ) / (n : ℝ)) = (a : ℝ) := by
      have hcast : ((∑ n ∈ B, Nat.lcmUpto S / n : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast hBsumNat
      have hBpos : ∀ n ∈ B, 0 < n := fun n hn => lt_of_lt_of_le (by norm_num) (hB2 n hn)
      calc
        (∑ n ∈ B, (Nat.lcmUpto S : ℝ) / (n : ℝ))
            = ∑ n ∈ B, ((Nat.lcmUpto S / n : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl
              intro n hn
              have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hBpos n hn))
              exact (Nat.cast_div (hBdiv n hn) hnne).symm
        _ = ((∑ n ∈ B, Nat.lcmUpto S / n : ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ = (a : ℝ) := hcast
    refine ⟨B, hB2, hBdiv, ?_, hBsumReal⟩
    intro n hn
    have h := hBle n hn
    simpa [nextH, hnext_eq] using h
  · -- endpoint a = lcmUpto S: use {2,3,6}
    have haL : (a : ℝ) = (Nat.lcmUpto S : ℝ) := by
      have : a = Nat.lcmUpto S := ha_eq
      rw [this]
    let B : Finset ℕ := {2, 3, 6}
    have h2dvd : 2 ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le_local (by norm_num) (by omega)
    have h3dvd : 3 ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le_local (by norm_num) (by omega)
    have h6dvd : 6 ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le_local (by norm_num) (by omega)
    have hBsum : (∑ n ∈ B, (Nat.lcmUpto S : ℝ) / (n : ℝ)) = (a : ℝ) := by
      rw [haL]
      unfold B
      norm_num [Finset.sum_insert, Finset.mem_insert]
      ring
    refine ⟨B, ?_, ?_, ?_, hBsum⟩
    · intro n hn
      unfold B at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> norm_num
    · intro n hn
      unfold B at hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · exact h2dvd
      · exact h3dvd
      · exact h6dvd
    · exact hBbound

end Erdos311DeepRec

namespace Erdos311DeepRec

lemma rho_ge_of_exp {R S : ℕ}
    (hS : Real.exp ((R : ℝ) / 200) ≤ (S : ℝ)) : R ≤ rho S := by
  have hlog : (R : ℝ) / 200 ≤ Real.log (S : ℝ) := by
    have hs := Real.log_le_log (Real.exp_pos ((R : ℝ) / 200)) hS
    simpa [Real.log_exp] using hs
  have hRle : (R : ℝ) ≤ 200 * Real.log (S : ℝ) := by linarith
  have hceil : 200 * Real.log (S : ℝ) ≤ (rho S : ℝ) := by
    dsimp [rho]
    exact Nat.le_ceil _
  have hRrho : (R : ℝ) ≤ (rho S : ℝ) := le_trans hRle hceil
  exact_mod_cast hRrho

lemma rho_ge_three_of_exp1000 {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    3 ≤ rho S := by
  have hlog : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
    have hs := Real.log_le_log (Real.exp_pos 1000) hS
    simpa [Real.log_exp] using hs
  have hceil : 200 * Real.log (S : ℝ) ≤ (rho S : ℝ) := by
    dsimp [rho]; exact Nat.le_ceil _
  have h3R : (3 : ℝ) ≤ (rho S : ℝ) := by linarith
  exact_mod_cast h3R

lemma rho_cast_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (rho S : ℝ) ≤ 201 * Real.log (S : ℝ) := by
  have hlog : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
    have hs := Real.log_le_log (Real.exp_pos 1000) hS
    simpa [Real.log_exp] using hs
  have hlt : (rho S : ℝ) < 200 * Real.log (S : ℝ) + 1 := by
    dsimp [rho]
    have hnonneg : (0 : ℝ) ≤ 200 * Real.log (S : ℝ) := by linarith
    simpa using (Nat.ceil_lt_add_one hnonneg)
  have h1 : (1 : ℝ) ≤ Real.log (S : ℝ) := by linarith
  nlinarith

lemma rho_sq_le_of_exp1000 {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (rho S) ^ 2 ≤ S := by
  have hlog1000 : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
    have hs := Real.log_le_log (Real.exp_pos 1000) hS
    simpa [Real.log_exp] using hs
  have hSpos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSnonneg : (0 : ℝ) ≤ (S : ℝ) := hSpos.le
  have hlog_le : Real.log (S : ℝ) ≤ 4 * (S : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div (x := (S : ℝ)) hSnonneg (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    have heq : (S : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (S : ℝ) ^ ((1 : ℝ) / 4) := by
      ring
    rwa [heq] at h
  have hrho := rho_cast_le hS
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (S : ℝ) := by linarith
  have hrho_nonneg : (0 : ℝ) ≤ (rho S : ℝ) := Nat.cast_nonneg _
  have hrho_sq_real : ((rho S : ℝ) ^ 2) ≤ (201 : ℝ) ^ 2 * (Real.log (S : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg hrho_nonneg hlog_nonneg]
  have hlogsq : (Real.log (S : ℝ)) ^ 2 ≤ (4 * (S : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    exact pow_le_pow_left₀ hlog_nonneg hlog_le 2
  have hrpow_sq : ((S : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (S : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((S : ℝ) ^ ((1 : ℝ) / 4)) 2]
    rw [← Real.rpow_mul hSnonneg]
    norm_num
  have hsqrt_eq : (S : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (S : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  have hthresh : ((646416 : ℝ) ^ 2) ≤ (S : ℝ) := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      linarith
    have h2pow : ((2 : ℝ) ^ 40) ≤ Real.exp 1000 := by
      calc
        (2 : ℝ) ^ 40 ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) hexp2 40
        _ = Real.exp 40 := by
          rw [← Real.exp_nat_mul]
          norm_num
        _ ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
    have hnum : ((646416 : ℝ) ^ 2) ≤ (2 : ℝ) ^ 40 := by norm_num
    exact le_trans hnum (le_trans h2pow hS)
  have hsqrt_large : (646416 : ℝ) ≤ Real.sqrt (S : ℝ) := by
    exact Real.le_sqrt_of_sq_le hthresh
  have hmul_sqrt : (646416 : ℝ) * Real.sqrt (S : ℝ) ≤ (Real.sqrt (S : ℝ)) ^ 2 := by
    have hsnonneg : (0 : ℝ) ≤ Real.sqrt (S : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hsqrt_sq : (Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) := Real.sq_sqrt hSnonneg
  have hcomb : ((rho S : ℝ) ^ 2) ≤ (S : ℝ) := by
    calc
      ((rho S : ℝ) ^ 2) ≤ (201 : ℝ) ^ 2 * (Real.log (S : ℝ)) ^ 2 := hrho_sq_real
      _ ≤ (201 : ℝ) ^ 2 * (4 * (S : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        have hc : (0 : ℝ) ≤ (201 : ℝ) ^ 2 := by norm_num
        exact mul_le_mul_of_nonneg_left hlogsq hc
      _ = (646416 : ℝ) * ((S : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by norm_num; ring
      _ = (646416 : ℝ) * Real.sqrt (S : ℝ) := by rw [hrpow_sq, hsqrt_eq]
      _ ≤ (Real.sqrt (S : ℝ)) ^ 2 := hmul_sqrt
      _ = (S : ℝ) := hsqrt_sq
  have hnat : (rho S) ^ 2 ≤ S := by
    have hcast : (((rho S) ^ 2 : ℕ) : ℝ) ≤ (S : ℝ) := by
      simpa using hcomb
    exact_mod_cast hcast
  exact hnat

end Erdos311DeepRec

namespace Erdos311DeepRec

lemma lcm_gt_two_mul_rho {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    2 * S < Nat.lcmUpto (rho S) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hlog1000 : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
    have hs := Real.log_le_log (Real.exp_pos 1000) hS
    simpa [Real.log_exp] using hs
  have hSposNat : 0 < S := by
    by_contra h
    have hzero : S = 0 := Nat.eq_zero_of_not_pos h
    subst hzero
    norm_num at hSpos
  have hr6 : 6 ≤ rho S := by
    have hexp_le : Real.exp ((6 : ℝ) / 200) ≤ (S : ℝ) := by
      apply le_trans ?_ hS
      exact Real.exp_le_exp.mpr (by norm_num)
    exact rho_ge_of_exp (R := 6) hexp_le
  have hlcm := Erdos311PhaseMix.half_log_two_mul_le_log_lcmUpto (rho S) hr6
  have hrho_lower : 200 * Real.log (S : ℝ) ≤ (rho S : ℝ) := by
    dsimp [rho]; exact Nat.le_ceil _
  have hlog2 := Real.log_two_gt_d9
  have hlog2_lt1000 : Real.log 2 < 1000 := by
    have h := Real.log_le_self (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have hloglcm_gt : Real.log ((2 * S : ℕ) : ℝ) < Real.log (Nat.lcmUpto (rho S) : ℝ) := by
    have h2S : ((2 * S : ℕ) : ℝ) = 2 * (S : ℝ) := by push_cast; ring
    rw [h2S, Real.log_mul (by norm_num) (ne_of_gt hSpos)]
    have hlog2_le : Real.log 2 ≤ Real.log (S : ℝ) := by linarith
    have hsum_le : Real.log 2 + Real.log (S : ℝ) ≤ 2 * Real.log (S : ℝ) := by linarith
    have hsq_lt : 2 * Real.log (S : ℝ) < (Real.log 2 / 2) * (rho S : ℝ) := by
      nlinarith
    linarith
  have hLpos : (0 : ℝ) < (Nat.lcmUpto (rho S) : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos (rho S)
  have h2pos : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := by
    have : 0 < 2 * S := Nat.mul_pos (by norm_num) hSposNat
    exact_mod_cast this
  have hreal : ((2 * S : ℕ) : ℝ) < (Nat.lcmUpto (rho S) : ℝ) :=
    (Real.log_lt_log_iff h2pos hLpos).mp hloglcm_gt
  exact_mod_cast hreal

noncomputable def baseH (r : ℕ) : ℕ := r * Erdos311DirectOracle.W r

noncomputable def iterH : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, H => H
  | k + 1, H => nextH (iterH k H)

noncomputable def baseR : ℕ := Nat.ceil (Real.exp 1000)

noncomputable def nextR (R : ℕ) : ℕ :=
  max R (max (Nat.ceil (Real.exp ((R : ℝ) / 200))) (Nat.ceil (Real.exp 1000)))

noncomputable def iterR : ℕ → ℕ
  | 0 => baseR
  | k + 1 => nextR (iterR k)

lemma iterR_le_succ (k : ℕ) : iterR k ≤ iterR (k + 1) := by
  dsimp [iterR, nextR]
  exact le_max_left _ _

lemma exp1000_le_of_ge_baseR {r : ℕ} (hr : baseR ≤ r) :
    Real.exp 1000 ≤ (r : ℝ) := by
  have hc : Real.exp 1000 ≤ (baseR : ℝ) := by
    dsimp [baseR]
    exact Nat.le_ceil _
  have hcast : (baseR : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact le_trans hc hcast

lemma exp1000_le_of_ge_nextR {R S : ℕ} (hS : nextR R ≤ S) :
    Real.exp 1000 ≤ (S : ℝ) := by
  have hle : Nat.ceil (Real.exp 1000) ≤ S := by
    have hmax : Nat.ceil (Real.exp 1000) ≤ nextR R :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans hmax hS
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)

lemma rho_ge_of_nextR {R S : ℕ} (hS : nextR R ≤ S) : R ≤ rho S := by
  have hle : Nat.ceil (Real.exp ((R : ℝ) / 200)) ≤ S := by
    have hmax : Nat.ceil (Real.exp ((R : ℝ) / 200)) ≤ nextR R :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans hmax hS
  have hexp : Real.exp ((R : ℝ) / 200) ≤ (S : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  exact rho_ge_of_exp hexp

lemma base_props {r : ℕ} (hr : baseR ≤ r) :
    r ≤ baseH r ∧ 0 < baseH r ∧ baseH r ≤ r ^ 2 := by
  have hre : Real.exp 1000 ≤ (r : ℝ) := exp1000_le_of_ge_baseR hr
  have hWpos : 0 < Erdos311DirectOracle.W r :=
    Erdos311DirectOracle.W_pos_of_exp hre
  have hW1 : 1 ≤ Erdos311DirectOracle.W r := hWpos
  have hWle : Erdos311DirectOracle.W r ≤ r :=
    Erdos311DirectOracle.W_le_S_of_exp hre
  have hrposR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hre
  have hrpos : 0 < r := by exact_mod_cast hrposR
  refine ⟨?_, ?_, ?_⟩
  · dsimp [baseH]
    calc r = r * 1 := by rw [mul_one]
      _ ≤ r * Erdos311DirectOracle.W r := Nat.mul_le_mul_left r hW1
  · dsimp [baseH]
    exact Nat.mul_pos hrpos hWpos
  · dsimp [baseH]
    rw [pow_two]
    exact Nat.mul_le_mul_left r hWle

lemma base_AFH {r : ℕ} (hr : baseR ≤ r) : AFH baseH r := by
  have hre : Real.exp 1000 ≤ (r : ℝ) := exp1000_le_of_ge_baseR hr
  intro a hgt hle
  have h := Erdos311Bootstrap.arbitraryFractionAt_baseOracle_endpoint (r := r) hre a hgt hle
  simpa [AFH, baseH] using h

lemma nextH_props {H : ℕ → ℕ} {R S : ℕ} (hS : nextR R ≤ S)
    (hge : ∀ r, R ≤ r → r ≤ H r)
    (hpos : ∀ r, R ≤ r → 0 < H r)
    (hub : ∀ r, R ≤ r → H r ≤ r ^ 2) :
    S ≤ nextH H S ∧ 0 < nextH H S ∧ nextH H S ≤ S ^ 2 := by
  have hSexp : Real.exp 1000 ≤ (S : ℝ) := exp1000_le_of_ge_nextR hS
  have hRrho : R ≤ rho S := rho_ge_of_nextR hS
  have hrho3 : 3 ≤ rho S := rho_ge_three_of_exp1000 hSexp
  have hrhoSq : (rho S) ^ 2 ≤ S := rho_sq_le_of_exp1000 hSexp
  have hHge := hge (rho S) hRrho
  have hHpos := hpos (rho S) hRrho
  have hHub := hub (rho S) hRrho
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hSexp
  have hSpos : 0 < S := by exact_mod_cast hSposR
  have hH1 : 1 ≤ H (rho S) := le_trans (by omega) hHge
  refine ⟨?_, ?_, ?_⟩
  · dsimp [nextH]
    calc S = S * 1 := by rw [mul_one]
      _ ≤ S * H (rho S) := Nat.mul_le_mul_left S hH1
  · dsimp [nextH]
    exact Nat.mul_pos hSpos hHpos
  · dsimp [nextH]
    calc S * H (rho S) ≤ S * (rho S) ^ 2 := Nat.mul_le_mul_left S hHub
      _ ≤ S * S := Nat.mul_le_mul_left S hrhoSq
      _ = S ^ 2 := by rw [pow_two]

lemma nextH_AFH {H : ℕ → ℕ} {R S : ℕ} (hS : nextR R ≤ S)
    (hAF : ∀ r, R ≤ r → AFH H r)
    (hge : ∀ r, R ≤ r → r ≤ H r)
    (hpos : ∀ r, R ≤ r → 0 < H r)
    (hub : ∀ r, R ≤ r → H r ≤ r ^ 2) :
    AFH (nextH H) S := by
  apply AFH_nextH (H := H) (R := R) (S0 := nextR R)
  · exact hAF
  · intro S hS
    exact rho_ge_of_nextR hS
  · intro S hS
    exact rho_ge_three_of_exp1000 (exp1000_le_of_ge_nextR hS)
  · exact hge
  · exact hpos
  · intro S hS
    exact lcm_gt_two_mul_rho (exp1000_le_of_ge_nextR hS)
  · intro S hS
    exact exp1000_le_of_ge_nextR hS
  · intro S hS
    have hSexp := exp1000_le_of_ge_nextR hS
    have hRrho := rho_ge_of_nextR hS
    exact le_trans (hub (rho S) hRrho) (rho_sq_le_of_exp1000 hSexp)
  · exact hS

theorem iter_props_AFH (k : ℕ) :
    (∀ S, iterR k ≤ S → AFH (iterH k baseH) S) ∧
    (∀ S, iterR k ≤ S →
      S ≤ iterH k baseH S ∧ 0 < iterH k baseH S ∧ iterH k baseH S ≤ S ^ 2) := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro S hS
        exact base_AFH hS
      · intro S hS
        exact base_props hS
  | succ k ih =>
      rcases ih with ⟨hAF, hprops⟩
      have hge : ∀ r, iterR k ≤ r → r ≤ iterH k baseH r :=
        fun r hr => (hprops r hr).1
      have hpos : ∀ r, iterR k ≤ r → 0 < iterH k baseH r :=
        fun r hr => (hprops r hr).2.1
      have hub : ∀ r, iterR k ≤ r → iterH k baseH r ≤ r ^ 2 :=
        fun r hr => (hprops r hr).2.2
      refine ⟨?_, ?_⟩
      · intro S hS
        have hS' : nextR (iterR k) ≤ S := hS
        have h := nextH_AFH (H := iterH k baseH) (R := iterR k) hS' hAF hge hpos hub
        simpa [iterH, iterR] using h
      · intro S hS
        have hS' : nextR (iterR k) ≤ S := hS
        have h := nextH_props (H := iterH k baseH) (R := iterR k) hS' hge hpos hub
        simpa [iterH, iterR] using h

theorem exists_AFH_iterH (k : ℕ) :
    ∃ S0 : ℕ, ∀ S, S0 ≤ S → AFH (iterH k baseH) S :=
  ⟨iterR k, (iter_props_AFH k).1⟩

theorem exists_smooth_covering_iterH (k : ℕ) :
    ∃ S0 : ℕ, ∀ S, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, n ≤ iterH k baseH S) ∧
        ((∑ n ∈ B, (1 : ℝ) / (n : ℝ)) = 1 - 1 / (Nat.lcmUpto S : ℝ)) := by
  refine ⟨max (iterR k) 6, ?_⟩
  intro S hS
  have hSiter : iterR k ≤ S := le_trans (le_max_left _ _) hS
  have hS6 : 6 ≤ S := le_trans (le_max_right _ _) hS
  let L : ℕ := Nat.lcmUpto S
  have hLpos : 0 < L := Nat.lcmUpto_pos S
  have h3dvd : 3 ∣ L := lcmUpto_dvd_of_le_local (by norm_num) (by omega)
  have hLge3 : 3 ≤ L := Nat.le_of_dvd hLpos h3dvd
  have hAF := (iter_props_AFH k).1 S hSiter
  have hgt : L < 2 * (L - 1) := by omega
  have hle : L - 1 ≤ L := by omega
  obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ := hAF (L - 1) hgt hle
  have hBsum' : (∑ n ∈ B, (L : ℝ) / (n : ℝ)) = ((L - 1 : ℕ) : ℝ) := by
    simpa [L] using hBsum
  have hBpos : ∀ n ∈ B, 0 < n := fun n hn => lt_of_lt_of_le (by norm_num) (hB2 n hn)
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hsum_div : (∑ n ∈ B, (1 : ℝ) / (n : ℝ)) = ((L - 1 : ℕ) : ℝ) / (L : ℝ) := by
    have hterm : ∀ n ∈ B, (1 : ℝ) / (n : ℝ) = ((L : ℝ) / (n : ℝ)) / (L : ℝ) := by
      intro n hn
      have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hBpos n hn))
      field_simp [hLposR.ne', hnne]
    calc
      (∑ n ∈ B, (1 : ℝ) / (n : ℝ))
          = ∑ n ∈ B, ((L : ℝ) / (n : ℝ)) / (L : ℝ) :=
            Finset.sum_congr rfl hterm
      _ = (∑ n ∈ B, (L : ℝ) / (n : ℝ)) / (L : ℝ) := by rw [Finset.sum_div]
      _ = ((L - 1 : ℕ) : ℝ) / (L : ℝ) := by rw [hBsum']
  have hsum_one : (∑ n ∈ B, (1 : ℝ) / (n : ℝ)) = 1 - 1 / (L : ℝ) := by
    rw [hsum_div]
    have hLsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L)]
      norm_num
    rw [hLsub]
    field_simp [hLposR.ne']
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have := hB2 n hn
    omega
  · intro n hn
    have := hBdiv n hn
    simpa [L] using this
  · intro n hn
    exact hBle n hn
  · simpa [L] using hsum_one

end Erdos311DeepRec

namespace Erdos311DeepRec

lemma one_le_W_of_six {S : ℕ} (hS : 6 ≤ S) :
    1 ≤ Erdos311DirectOracle.W S := by
  unfold Erdos311DirectOracle.W
  apply Nat.le_floor
  have hlog : (1 : ℝ) ≤ Real.log (S : ℝ) := by
    have h6 : (Real.exp 1) < (6 : ℝ) := by
      have h3 := Real.exp_one_lt_three
      norm_num at h3 ⊢
      linarith
    have h6S : (6 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hlog := Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt h6) h6S)
    simpa using hlog
  have hsq : (1 : ℝ) ≤ (Real.log (S : ℝ)) ^ 2 := by nlinarith
  have h1000 : (1 : ℝ) ≤ 1000 * (Real.log (S : ℝ)) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1000 by norm_num)
    nlinarith
  simpa using h1000

lemma W_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Erdos311DirectOracle.W a ≤ Erdos311DirectOracle.W b := by
  unfold Erdos311DirectOracle.W
  apply Nat.floor_mono
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha)
  have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log hapos (by exact_mod_cast hab)
  have hlog_nonneg : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hpow : (Real.log (a : ℝ)) ^ 2 ≤ (Real.log (b : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog 2
  nlinarith

lemma baseH_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    baseH a ≤ baseH b := by
  dsimp [baseH]
  exact Nat.mul_le_mul hab (W_mono_of_one_le ha hab)

lemma rho_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    rho a ≤ rho b := by
  dsimp [rho]
  apply Nat.ceil_mono
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha)
  have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log hapos (by exact_mod_cast hab)
  nlinarith

lemma six_le_rho {S : ℕ} (hS : 6 ≤ S) : 6 ≤ rho S := by
  have hlog : (1 : ℝ) ≤ Real.log (S : ℝ) := by
    have h6 : (Real.exp 1) < (6 : ℝ) := by
      have h3 := Real.exp_one_lt_three
      norm_num at h3 ⊢
      linarith
    have h6S : (6 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hlog := Real.log_le_log (Real.exp_pos 1) (le_trans (le_of_lt h6) h6S)
    simpa using hlog
  have hceil : 200 * Real.log (S : ℝ) ≤ (rho S : ℝ) := by
    dsimp [rho]; exact Nat.le_ceil _
  have h6R : (6 : ℝ) ≤ (rho S : ℝ) := by linarith
  exact_mod_cast h6R

lemma iterH_mono (k : ℕ) {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) :
    iterH k baseH a ≤ iterH k baseH b := by
  induction k generalizing a b with
  | zero =>
      dsimp [iterH]
      exact baseH_mono_of_one_le (by omega) hab
  | succ k ih =>
      dsimp [iterH, nextH]
      apply Nat.mul_le_mul hab
      exact ih (six_le_rho ha) (rho_mono_of_one_le (by omega) hab)

lemma one_le_iterH (k : ℕ) {S : ℕ} (hS : 6 ≤ S) :
    1 ≤ iterH k baseH S := by
  induction k generalizing S with
  | zero =>
      dsimp [iterH, baseH]
      have hW := one_le_W_of_six hS
      have hS1 : 1 ≤ S := by omega
      calc (1 : ℕ) = 1 * 1 := by rw [mul_one]
        _ ≤ S * Erdos311DirectOracle.W S := Nat.mul_le_mul hS1 hW
  | succ k ih =>
      dsimp [iterH, nextH]
      have h1 : 1 ≤ iterH k baseH (rho S) := ih (six_le_rho hS)
      have hS1 : 1 ≤ S := by omega
      calc (1 : ℕ) = 1 * 1 := by rw [mul_one]
        _ ≤ S * iterH k baseH (rho S) := Nat.mul_le_mul hS1 h1

noncomputable def weight (k S : ℕ) : ℝ :=
  (iterH k baseH S : ℝ) / (S : ℝ)

lemma weight_zero_eq {S : ℕ} (hS : 0 < S) :
    weight 0 S = (Erdos311DirectOracle.W S : ℝ) := by
  dsimp [weight, iterH, baseH]
  rw [Nat.cast_mul]
  have hSc : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
  field_simp [hSc]

lemma weight_succ_eq (k S : ℕ) (hS : 0 < S) :
    weight (k + 1) S = (iterH k baseH (rho S) : ℝ) := by
  dsimp [weight, iterH, nextH]
  rw [Nat.cast_mul]
  have hSc : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS)
  field_simp [hSc]

lemma weight_mono (k : ℕ) {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) :
    weight k a ≤ weight k b := by
  cases k with
  | zero =>
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      rw [weight_zero_eq ha0, weight_zero_eq hb0]
      exact_mod_cast W_mono_of_one_le (by omega) hab
  | succ k =>
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      rw [weight_succ_eq k a ha0, weight_succ_eq k b hb0]
      exact_mod_cast iterH_mono k (six_le_rho ha)
        (rho_mono_of_one_le (by omega) hab)

lemma weight_ge_one (k : ℕ) {S : ℕ} (hS : 6 ≤ S) : 1 ≤ weight k S := by
  cases k with
  | zero =>
      have hpos : 0 < S := by omega
      rw [weight_zero_eq hpos]
      exact_mod_cast one_le_W_of_six hS
  | succ k =>
      have hpos : 0 < S := by omega
      rw [weight_succ_eq k S hpos]
      exact_mod_cast one_le_iterH k (six_le_rho hS)

lemma log_sq_le_sixteen_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) hNnonneg (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    have heq : (N : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring
    rwa [heq] at h
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 2
  have hrpow_sq : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 4)) 2]
    rw [← Real.rpow_mul hNnonneg]
    norm_num
  have hsqrt_eq : (N : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  calc
    (Real.log (N : ℝ)) ^ 2 ≤ (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := hsq
    _ = 16 * ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
    _ = 16 * Real.sqrt (N : ℝ) := by rw [hrpow_sq, hsqrt_eq]

lemma W_le_16000_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (Erdos311DirectOracle.W N : ℝ) ≤ 16000 * Real.sqrt (N : ℝ) := by
  have hWN : (Erdos311DirectOracle.W N : ℝ) ≤ 1000 * (Real.log (N : ℝ)) ^ 2 := by
    unfold Erdos311DirectOracle.W
    have hnonneg : (0 : ℝ) ≤ 1000 * (Real.log (N : ℝ)) ^ 2 := by positivity
    exact Nat.floor_le hnonneg
  have hlog := log_sq_le_sixteen_sqrt hN
  nlinarith

lemma rho_sq_le_646416_sqrt {N : ℕ} (hN : Real.exp 1000 ≤ (N : ℝ)) :
    ((rho N : ℝ) ^ 2) ≤ 646416 * Real.sqrt (N : ℝ) := by
  have hN1 : 1 ≤ N := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1000 := by
      have h := Real.add_one_le_exp 1000
      linarith
    have h1R : (1 : ℝ) ≤ (N : ℝ) := le_trans hexp1 hN
    exact_mod_cast h1R
  have hrho := rho_cast_le hN
  have hlog := log_sq_le_sixteen_sqrt hN1
  have hrhonn : (0 : ℝ) ≤ (rho N : ℝ) := Nat.cast_nonneg _
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1000 : (1000 : ℝ) ≤ Real.log (N : ℝ) := by
      have hs := Real.log_le_log (Real.exp_pos 1000) hN
      simpa [Real.log_exp] using hs
    linarith
  have hsq : ((rho N : ℝ) ^ 2) ≤ (201 : ℝ)^2 * (Real.log (N : ℝ))^2 := by
    nlinarith [mul_nonneg hrhonn hlog_nonneg]
  have hconst : (201 : ℝ)^2 * (Real.log (N : ℝ))^2 ≤ 646416 * Real.sqrt (N : ℝ) := by
    have : (201 : ℝ)^2 * (Real.log (N : ℝ))^2 ≤ (201 : ℝ)^2 * (16 * Real.sqrt (N : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hlog (by norm_num)
    norm_num at this ⊢
    linarith
  exact le_trans hsq hconst

lemma weight_le_sqrt_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      weight k N ≤ 646416 * Real.sqrt (N : ℝ) := by
  let N0 : ℕ := max (Nat.ceil (Real.exp ((iterR k : ℝ) / 200))) (Nat.ceil (Real.exp 1000))
  apply Filter.eventually_atTop.2
  refine ⟨max N0 6, ?_⟩
  intro N hN
  have hN6 : 6 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hExp1000 : Real.exp 1000 ≤ (N : ℝ) := by
    have hle : Nat.ceil (Real.exp 1000) ≤ N :=
      le_trans (le_max_right _ _) hN0
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  have hRrho : iterR k ≤ rho N := by
    have hle : Nat.ceil (Real.exp ((iterR k : ℝ) / 200)) ≤ N :=
      le_trans (le_max_left _ _) hN0
    have hexp : Real.exp ((iterR k : ℝ) / 200) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    exact rho_ge_of_exp hexp
  have hrhoSq := rho_sq_le_646416_sqrt hExp1000
  cases k with
  | zero =>
      have hN1 : 1 ≤ N := by omega
      have hW := W_le_16000_sqrt hN1
      have hpos : 0 < N := by omega
      rw [weight_zero_eq hpos]
      have h16 : (16000 : ℝ) * Real.sqrt (N : ℝ) ≤ 646416 * Real.sqrt (N : ℝ) := by
        have hsqrt : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        nlinarith
      exact le_trans hW h16
  | succ k =>
      have hpos : 0 < N := by omega
      rw [weight_succ_eq k N hpos]
      have hRrho' : iterR k ≤ rho N :=
        le_trans (iterR_le_succ k) hRrho
      have hbound := (iter_props_AFH k).2 (rho N) hRrho'
      have hle : iterH k baseH (rho N) ≤ (rho N) ^ 2 := hbound.2.2
      have hcast : (iterH k baseH (rho N) : ℝ) ≤ ((rho N) ^ 2 : ℕ) := by
        exact_mod_cast hle
      have hcast2 : ((rho N) ^ 2 : ℕ) = (rho N : ℝ) ^ 2 := by norm_num
      rw [hcast2] at hcast
      exact le_trans hcast hrhoSq

end Erdos311DeepRec

namespace Erdos311DeepRec

theorem delta_le_of_weight_covering
    (Wt : ℕ → ℝ) (S0 : ℕ) (hS0 : 6 ≤ S0)
    (hWmono : ∀ a b, 6 ≤ a → a ≤ b → Wt a ≤ Wt b)
    (hWone : ∀ a, 6 ≤ a → 1 ≤ Wt a)
    (hcov : ∀ S, S0 ≤ S → ∃ B : Finset ℕ,
      (∀ n ∈ B, 1 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
      (∀ n ∈ B, (n : ℝ) ≤ (S : ℝ) * Wt S) ∧
      ((∑ n ∈ B, (1 : ℝ) / (n : ℝ)) = 1 - 1 / (Nat.lcmUpto S : ℝ)))
    (hWsqrt : ∀ᶠ N : ℕ in Filter.atTop,
      Wt N ≤ (646416 : ℝ) * Real.sqrt (N : ℝ)) :
    ∃ c N0, 0 < c ∧ ∀ N, N0 ≤ N →
      Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / Wt N) := by
  let c0 : ℝ := 1 / 4
  have hc0pos : 0 < c0 := by dsimp [c0]; norm_num
  have hc0le1 : c0 ≤ 1 := by dsimp [c0]; norm_num
  let K : ℝ := (646416 : ℝ) * (2 * ((S0 : ℝ) + 2)) / c0
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hWsqrt' : ∀ᶠ N : ℕ in Filter.atTop,
      Wt N ≤ (646416 : ℝ) * Real.sqrt (N : ℝ) := hWsqrt
  obtain ⟨Nsqrt, hNsqrt⟩ := Filter.eventually_atTop.1 hWsqrt'
  let Nlarge : ℕ := Nat.ceil (K ^ 2)
  let N0 : ℕ := max (max Nsqrt Nlarge) 6
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  intro N hN
  have hNsqrtN : Nsqrt ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNlargeN : Nlarge ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN6 : 6 ≤ N := le_trans (le_max_right _ _) hN
  have hNposNat : 0 < N := by omega
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hWsqrtN : Wt N ≤ (646416 : ℝ) * Real.sqrt (N : ℝ) := hNsqrt N hNsqrtN
  have hWt1 : 1 ≤ Wt N := hWone N hN6
  have hWtpos : 0 < Wt N := lt_of_lt_of_le zero_lt_one hWt1
  have hKle_sqrt : K ≤ Real.sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hKN : K ^ 2 ≤ (N : ℝ) := by
      have hNat : K ^ 2 ≤ (Nlarge : ℝ) := by
        dsimp [Nlarge]
        have hc := Nat.le_ceil (K ^ 2)
        simpa using hc
      have hcast : (Nlarge : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlargeN
      exact le_trans hNat hcast
    exact hKN
  let x : ℕ → ℝ := fun N => c0 * (N : ℝ) / Wt N
  have hx_ge : 2 * ((S0 : ℝ) + 2) ≤ x N := by
    have hcmp : (c0 * (N : ℝ)) / ((646416 : ℝ) * Real.sqrt (N : ℝ)) ≤ x N := by
      dsimp [x]
      exact div_le_div_of_nonneg_left (by positivity) hWtpos hWsqrtN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast hNposNat
    have hsqrt_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt hNnonneg
    have heq : (c0 * (N : ℝ)) / ((646416 : ℝ) * Real.sqrt (N : ℝ)) =
        (c0 / (646416 : ℝ)) * Real.sqrt (N : ℝ) := by
      field_simp [hsqrt_pos.ne']
      rw [hsqrt_sq]
    have hKmul : (c0 / (646416 : ℝ)) * K = 2 * ((S0 : ℝ) + 2) := by
      dsimp [K]
      field_simp [hc0pos.ne']
    have hle_mul : (c0 / (646416 : ℝ)) * K ≤
        (c0 / (646416 : ℝ)) * Real.sqrt (N : ℝ) := by
      exact mul_le_mul_of_nonneg_left hKle_sqrt (by positivity)
    rw [heq] at hcmp
    calc
      2 * ((S0 : ℝ) + 2) = (c0 / (646416 : ℝ)) * K := hKmul.symm
      _ ≤ (c0 / (646416 : ℝ)) * Real.sqrt (N : ℝ) := hle_mul
      _ ≤ x N := hcmp
  let S : ℕ := Nat.floor (x N)
  have hx_nonneg : 0 ≤ x N := by linarith [hx_ge, hS0]
  have hS_le_x : (S : ℝ) ≤ x N := Nat.floor_le hx_nonneg
  have hS_half : x N / 2 ≤ (S : ℝ) := by
    have hlt : x N < (S : ℝ) + 1 := Nat.lt_floor_add_one (x N)
    have hxbig : (16 : ℝ) ≤ x N := by
      have hS0R : (6 : ℝ) ≤ (S0 : ℝ) := by exact_mod_cast hS0
      linarith [hx_ge]
    linarith
  have hSgeS0 : S0 ≤ S := by
    have hR : (S0 : ℝ) ≤ (S : ℝ) := by
      have hS0R : (0 : ℝ) ≤ (S0 : ℝ) := Nat.cast_nonneg S0
      linarith [hS_half, hx_ge]
    exact_mod_cast hR
  have hSge6 : 6 ≤ S := le_trans hS0 hSgeS0
  have hSpos : 0 < S := by omega
  have hx_le_N : x N ≤ (N : ℝ) := by
    dsimp [x]
    rw [div_le_iff₀ hWtpos]
    have h1 : c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hc0le1, hNnonneg]
    have h2 : (N : ℝ) ≤ (N : ℝ) * Wt N := by
      have hm := mul_le_mul_of_nonneg_left hWt1 hNnonneg
      simpa using hm
    linarith
  have hSleN_real : (S : ℝ) ≤ (N : ℝ) := le_trans hS_le_x hx_le_N
  have hSleN_nat : S ≤ N := by exact_mod_cast hSleN_real
  obtain ⟨B, hB1, hBdiv, hBle, hBsum⟩ := hcov S hSgeS0
  have hBsub : B ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hB1 n hn, ?_⟩
    have hWS_le : Wt S ≤ Wt N := hWmono S N hSge6 hSleN_nat
    have hWtS_nonneg : 0 ≤ Wt S := by have := hWone S hSge6; linarith
    have hprod : (S : ℝ) * Wt S ≤ x N * Wt N := by
      apply mul_le_mul hS_le_x hWS_le hWtS_nonneg hx_nonneg
    have hxmul : x N * Wt N = c0 * (N : ℝ) := by
      dsimp [x]
      field_simp [hWtpos.ne']
    have hc0N : c0 * (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [hc0le1, hNnonneg]
    have hprod_le_N : (S : ℝ) * Wt S ≤ (N : ℝ) := by
      calc
        (S : ℝ) * Wt S ≤ x N * Wt N := hprod
        _ = c0 * (N : ℝ) := hxmul
        _ ≤ (N : ℝ) := hc0N
    have hleR : (n : ℝ) ≤ (N : ℝ) := le_trans (hBle n hn) hprod_le_N
    exact_mod_cast hleR
  have hdelta := Erdos311ResiduePool.Erdos311Transfer.delta_le_of_smooth_cover
      hSge6 hBsub hBsum
  have hS_lower : c0 * (N : ℝ) / (2 * Wt N) ≤ (S : ℝ) := by
    have hxh : x N / 2 = c0 * (N : ℝ) / (2 * Wt N) := by
      dsimp [x]
      field_simp [hWtpos.ne']
    rw [← hxh]
    exact hS_half
  let c : ℝ := (Real.log 2 / 2) * c0 / 2
  have hlog2pos : 0 < Real.log 2 / 2 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith
  have harg : c * (N : ℝ) / Wt N ≤ (Real.log 2 / 2) * (S : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hS_lower (le_of_lt hlog2pos)
    have heq : (Real.log 2 / 2) * (c0 * (N : ℝ) / (2 * Wt N)) =
        c * (N : ℝ) / Wt N := by
      dsimp [c]
      field_simp [hWtpos.ne']
    rw [heq] at hmul
    exact hmul
  have hargneg : -(Real.log 2 / 2) * (S : ℝ) ≤ -c * (N : ℝ) / Wt N := by
    have hneg := neg_le_neg harg
    have hL : -(Real.log 2 / 2) * (S : ℝ) =
        -((Real.log 2 / 2) * (S : ℝ)) := by ring
    have hR : -c * (N : ℝ) / Wt N = -(c * (N : ℝ) / Wt N) := by
      field_simp [hWtpos.ne']
    rw [hL, hR]
    exact hneg
  have hrhs : Real.exp (-(Real.log 2 / 2) * (S : ℝ)) ≤
      Real.exp (-c * (N : ℝ) / Wt N) := Real.exp_le_exp.mpr hargneg
  exact le_trans hdelta hrhs

end Erdos311DeepRec

namespace Erdos311DeepRec

theorem delta_le_weight_bound (k : ℕ) :
    ∃ c N0, 0 < c ∧ ∀ N, N0 ≤ N →
      Erdos311.delta N ≤
        Real.exp (-c * (N : ℝ) / weight k N) := by
  obtain ⟨Scov, hScov⟩ := exists_smooth_covering_iterH k
  let S0 : ℕ := max Scov (max (iterR k) 6)
  have hS0 : 6 ≤ S0 := le_trans (le_max_right _ _) (le_max_right _ _)
  apply delta_le_of_weight_covering (fun S => weight k S) S0 hS0
  · intro a b ha hab
    exact weight_mono k ha hab
  · intro a ha
    exact weight_ge_one k ha
  · intro S hS
    dsimp [S0] at hS
    have hSc : Scov ≤ S := le_trans (le_max_left _ _) hS
    have hS6 : 6 ≤ S :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hS)
    have hSpos : 0 < S := by omega
    obtain ⟨B, hB1, hBdiv, hBle, hBsum⟩ := hScov S hSc
    refine ⟨B, hB1, hBdiv, ?_, hBsum⟩
    have hmul : (S : ℝ) * weight k S = (iterH k baseH S : ℝ) := by
      dsimp [weight]
      have hScR : (S : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hSpos)
      field_simp [hScR]
    intro n hn
    rw [hmul]
    exact_mod_cast hBle n hn
  · exact weight_le_sqrt_eventually k

end Erdos311DeepRec

namespace Erdos311DeepRec

noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.log (iterLog k x)

lemma eventually_iterLog_ge (j : ℕ) (A : ℝ) :
    ∀ᶠ S : ℕ in Filter.atTop, A ≤ iterLog j (S : ℝ) := by
  induction j generalizing A with
  | zero =>
      apply Filter.eventually_atTop.2
      refine ⟨Nat.ceil (max A 0), ?_⟩
      intro S hS
      dsimp [iterLog]
      have hceil : max A 0 ≤ (Nat.ceil (max A 0) : ℝ) := Nat.le_ceil _
      have hSA : max A 0 ≤ (S : ℝ) := le_trans hceil (by exact_mod_cast hS)
      exact le_trans (le_max_left _ _) hSA
  | succ j ih =>
      have hExp := ih (Real.exp A)
      apply hExp.mono
      intro S hS
      have hpos : 0 < iterLog j (S : ℝ) :=
        lt_of_lt_of_le (Real.exp_pos A) hS
      have hlog := Real.log_le_log (Real.exp_pos A) hS
      dsimp [iterLog]
      simpa [Real.log_exp] using hlog

lemma eventually_exp1000_le_nat :
    ∀ᶠ S : ℕ in Filter.atTop, Real.exp 1000 ≤ (S : ℝ) := by
  apply Filter.eventually_atTop.2
  refine ⟨Nat.ceil (Real.exp 1000), ?_⟩
  intro S hS
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast hS)

lemma eventually_iterLog_rho_bounds_one :
    ∀ᶠ S : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * iterLog 2 (S : ℝ) ≤ iterLog 1 ((rho S : ℕ) : ℝ) ∧
      iterLog 1 ((rho S : ℕ) : ℝ) ≤ 2 * iterLog 2 (S : ℝ) := by
  have hExp := eventually_exp1000_le_nat
  have hL := eventually_iterLog_ge 2 (Real.log 201)
  filter_upwards [hExp, hL] with S hExpS hLS
  have hSlog : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1000) hExpS
    simpa [Real.log_exp] using h
  have hlogpos : 0 < Real.log (S : ℝ) := by linarith
  have hrho_le : (rho S : ℝ) ≤ 201 * Real.log (S : ℝ) := rho_cast_le hExpS
  have hrho_ge : 200 * Real.log (S : ℝ) ≤ (rho S : ℝ) := by
    dsimp [rho]
    exact Nat.le_ceil _
  have h200pos : 0 < 200 * Real.log (S : ℝ) := by positivity
  have hrho_pos : 0 < (rho S : ℝ) := lt_of_lt_of_le h200pos hrho_ge
  have hlow := Real.log_le_log h200pos hrho_ge
  rw [Real.log_mul (by norm_num : (200 : ℝ) ≠ 0) hlogpos.ne'] at hlow
  have hup := Real.log_le_log hrho_pos hrho_le
  rw [Real.log_mul (by norm_num : (201 : ℝ) ≠ 0) hlogpos.ne'] at hup
  have hlog201pos : 0 < Real.log 201 := Real.log_pos (by norm_num)
  have hlog200_nonneg : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  have hL2pos : 0 < iterLog 2 (S : ℝ) := lt_of_lt_of_le hlog201pos hLS
  dsimp [iterLog] at hLS hlow hup ⊢
  constructor
  · have hstep : (1 / 2 : ℝ) * Real.log (Real.log (S : ℝ)) ≤
        Real.log 200 + Real.log (Real.log (S : ℝ)) := by nlinarith
    exact le_trans hstep hlow
  · have hstep : Real.log 201 + Real.log (Real.log (S : ℝ)) ≤
        2 * Real.log (Real.log (S : ℝ)) := by linarith
    exact le_trans hup hstep

lemma eventually_iterLog_rho_bounds (i : ℕ) (hi : 1 ≤ i) :
    ∀ᶠ S : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * iterLog (i + 1) (S : ℝ) ≤ iterLog i ((rho S : ℕ) : ℝ) ∧
      iterLog i ((rho S : ℕ) : ℝ) ≤ 2 * iterLog (i + 1) (S : ℝ) := by
  induction i with
  | zero => omega
  | succ j ih =>
      rcases Nat.eq_zero_or_pos j with hzero | hjpos
      · subst j
        simpa using eventually_iterLog_rho_bounds_one
      · have hIH := ih hjpos
        have hL2 := eventually_iterLog_ge (j + 2) (2 * Real.log 2)
        have hL1 := eventually_iterLog_ge (j + 1) 2
        filter_upwards [hIH, hL2, hL1] with S hIHs hL2s hL1s
        set L1 : ℝ := iterLog (j + 1) (S : ℝ)
        set L2 : ℝ := iterLog (j + 2) (S : ℝ)
        have hL2def : L2 = Real.log L1 := rfl
        have hL1pos : 0 < L1 := by linarith
        obtain ⟨hlo, hup⟩ := hIHs
        have hApos : 0 < iterLog j ((rho S : ℕ) : ℝ) := by
          have hhalfpos : 0 < (1 / 2 : ℝ) * L1 := by linarith
          exact lt_of_lt_of_le hhalfpos hlo
        have hloglo := Real.log_le_log (by linarith : 0 < (1 / 2 : ℝ) * L1) hlo
        have hloghi := Real.log_le_log hApos hup
        have hloghalf : Real.log ((1 / 2 : ℝ) * L1) =
            -Real.log 2 + Real.log L1 := by
          rw [Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) hL1pos.ne']
          have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
          rw [hinv]
        have hlogtwo : Real.log (2 * L1) = Real.log 2 + Real.log L1 := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL1pos.ne']
        rw [hloghalf, ← hL2def] at hloglo
        rw [hlogtwo, ← hL2def] at hloghi
        have hlogA : iterLog (j + 1) ((rho S : ℕ) : ℝ) =
            Real.log (iterLog j ((rho S : ℕ) : ℝ)) := rfl
        constructor
        · change (1 / 2 : ℝ) * L2 ≤ iterLog (j + 1) ((rho S : ℕ) : ℝ)
          rw [hlogA]
          nlinarith
        · change iterLog (j + 1) ((rho S : ℕ) : ℝ) ≤ 2 * L2
          rw [hlogA]
          nlinarith

end Erdos311DeepRec

namespace Erdos311DeepRec

lemma eventually_rho_ge_of_nat (N : ℕ) :
    ∀ᶠ S : ℕ in Filter.atTop, N ≤ rho S := by
  apply Filter.eventually_atTop.2
  refine ⟨Nat.ceil (Real.exp ((N : ℝ) / 200)), ?_⟩
  intro S hS
  apply rho_ge_of_exp
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast hS)

lemma eventually_rho_log_bounds_upto (k : ℕ) :
    ∀ᶠ S : ℕ in Filter.atTop,
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        0 ≤ iterLog i ((rho S : ℕ) : ℝ) ∧
        iterLog i ((rho S : ℕ) : ℝ) ≤ 2 * iterLog (i + 1) (S : ℝ) := by
  induction k with
  | zero =>
      apply Filter.Eventually.of_forall
      intro S i hi hik
      omega
  | succ k ih =>
      have hnew := eventually_iterLog_rho_bounds (k + 1) (by omega)
      have hzero := eventually_iterLog_ge (k + 2) (0 : ℝ)
      filter_upwards [ih, hnew, hzero] with S hIH hnewS hzeroS i hi hik
      by_cases hle : i ≤ k
      · exact hIH i hi hle
      · have hik' : i = k + 1 := by omega
        subst i
        constructor
        · have hlow := hnewS.1
          nlinarith
        · exact hnewS.2

noncomputable def iterLogProd (k S : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, iterLog (i + 1) (S : ℝ)

lemma iterLogProd_succ_shift (k S : ℕ) :
    iterLogProd (k + 1) S =
      iterLog 1 (S : ℝ) * ∏ i ∈ Finset.range k, iterLog (i + 2) (S : ℝ) := by
  dsimp [iterLogProd]
  rw [Finset.prod_range_succ', mul_comm]

lemma eventually_iterLog_nonneg_upto (m : ℕ) :
    ∀ᶠ S : ℕ in Filter.atTop,
      ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ iterLog j (S : ℝ) := by
  induction m with
  | zero =>
      apply Filter.Eventually.of_forall
      intro S j hj hjm
      omega
  | succ m ih =>
      have hlast := eventually_iterLog_ge (m + 1) (0 : ℝ)
      filter_upwards [ih, hlast] with S hIH hlastS j hj hjm
      by_cases hle : j ≤ m
      · exact hIH j hj hle
      · have hj' : j = m + 1 := by omega
        subst j
        exact hlastS

lemma eventually_weight_le_iterLog_prod (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ S : ℕ in Filter.atTop,
        weight k S ≤
          C * iterLogProd k S * (iterLog (k + 1) (S : ℝ)) ^ 2 := by
  induction k with
  | zero =>
      refine ⟨1000, by norm_num, ?_⟩
      apply Filter.eventually_atTop.2
      refine ⟨6, ?_⟩
      intro S hS
      have hSpos : 0 < S := by omega
      rw [weight_zero_eq hSpos]
      have hWN : (Erdos311DirectOracle.W S : ℝ) ≤
          1000 * (Real.log (S : ℝ)) ^ 2 := by
        dsimp [Erdos311DirectOracle.W]
        exact Nat.floor_le (by positivity)
      have hprod0 : iterLogProd 0 S = 1 := by
        dsimp [iterLogProd]
      have hiter1 : iterLog 1 (S : ℝ) = Real.log (S : ℝ) := rfl
      rw [hprod0, hiter1]
      simpa using hWN
  | succ k ih =>
      obtain ⟨C, hCpos, hIH⟩ := ih
      obtain ⟨Nk, hNk⟩ := Filter.eventually_atTop.1 hIH
      have hRhoN := eventually_rho_ge_of_nat Nk
      have hExp := eventually_exp1000_le_nat
      have hBounds := eventually_rho_log_bounds_upto k
      have hNew := eventually_iterLog_rho_bounds (k + 1) (by omega)
      have hNonneg := eventually_iterLog_nonneg_upto (k + 2)
      refine ⟨201 * 4 * (2 : ℝ) ^ k * C, by positivity, ?_⟩
      filter_upwards [hRhoN, hExp, hBounds, hNew, hNonneg] with
        S hRhoNs hExpS hBoundsS hNewS hNonnegS
      have hRhoPos : 0 < rho S := by
        have h3 := rho_ge_three_of_exp1000 hExpS
        omega
      have hSpos : 0 < S := by
        have hposExp : 0 < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hExpS
        exact_mod_cast hposExp
      have hSlog : (1000 : ℝ) ≤ Real.log (S : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 1000) hExpS
        simpa [Real.log_exp] using h
      have hLog1pos : 0 < iterLog 1 (S : ℝ) := by
        change 0 < Real.log (S : ℝ)
        linarith
      have hRhoPosR : (0 : ℝ) < (rho S : ℝ) := by exact_mod_cast hRhoPos
      have hRec : weight (k + 1) S = (rho S : ℝ) * weight k (rho S) := by
        rw [weight_succ_eq k S hSpos]
        dsimp [weight]
        have hrho_ne : ((rho S : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt hRhoPos)
        field_simp [hrho_ne]
      have hBoundRho := hNk (rho S) hRhoNs
      set P : ℝ := iterLogProd k (rho S)
      set L : ℝ := iterLog (k + 1) ((rho S : ℕ) : ℝ)
      set Rprod : ℝ := ∏ i ∈ Finset.range k, iterLog (i + 2) (S : ℝ)
      have hProdLe : P ≤ (2 : ℝ) ^ k * Rprod := by
        dsimp [P, Rprod, iterLogProd]
        calc
          ∏ i ∈ Finset.range k, iterLog (i + 1) ((rho S : ℕ) : ℝ)
              ≤ ∏ i ∈ Finset.range k,
                  (2 * iterLog ((i + 1) + 1) (S : ℝ)) := by
                apply Finset.prod_le_prod₀
                · intro i hi
                  have hik : i + 1 ≤ k := by
                    have hi' := Finset.mem_range.mp hi
                    omega
                  exact (hBoundsS (i + 1) (by omega) hik).1
                · intro i hi
                  have hik : i + 1 ≤ k := by
                    have hi' := Finset.mem_range.mp hi
                    omega
                  exact (hBoundsS (i + 1) (by omega) hik).2
          _ = (2 : ℝ) ^ k *
                  ∏ i ∈ Finset.range k, iterLog (i + 2) (S : ℝ) := by
                rw [Finset.prod_mul_distrib]
                simp [Finset.prod_const, Finset.card_range]
      have hRhoLe : (rho S : ℝ) ≤ 201 * iterLog 1 (S : ℝ) := by
        change (rho S : ℝ) ≤ 201 * Real.log (S : ℝ)
        exact rho_cast_le hExpS
      have hProdNonneg : 0 ≤ P := by
        dsimp [P, iterLogProd]
        apply Finset.prod_nonneg
        intro i hi
        have hik : i + 1 ≤ k := by
          have hi' := Finset.mem_range.mp hi
          omega
        exact (hBoundsS (i + 1) (by omega) hik).1
      have hRestNonneg : 0 ≤ Rprod := by
        dsimp [Rprod]
        apply Finset.prod_nonneg
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact hNonnegS (i + 2) (by omega) (by omega)
      have hLnonneg : 0 ≤ L := by
        dsimp [L]
        have hlow := hNewS.1
        have hz := hNonnegS (k + 2) (by omega) (by omega)
        nlinarith
      set B : ℝ := 2 * iterLog (k + 2) (S : ℝ)
      have hupper : L ≤ B := by
        dsimp [L, B]
        have hup := hNewS.2
        have hcast : (k + 1) + 1 = k + 2 := by omega
        simpa [hcast] using hup
      have hsq : L ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hLnonneg hupper 2
      have hShift := iterLogProd_succ_shift k S
      have hP1nonneg : 0 ≤ iterLogProd (k + 1) S := by
        rw [hShift]
        exact mul_nonneg (le_of_lt hLog1pos) hRestNonneg
      have hL1nonneg : 0 ≤ 201 * iterLog 1 (S : ℝ) := by
        positivity
      have hstep1 : (rho S : ℝ) * weight k (rho S) ≤
          (rho S : ℝ) * (C * P * L ^ 2) :=
        mul_le_mul_of_nonneg_left hBoundRho (le_of_lt hRhoPosR)
      have hstep2 : (rho S : ℝ) * P ≤
          (201 * iterLog 1 (S : ℝ)) * ((2 : ℝ) ^ k * Rprod) :=
        mul_le_mul hRhoLe hProdLe hProdNonneg hL1nonneg
      have hCL2nonneg : 0 ≤ C * L ^ 2 := mul_nonneg (le_of_lt hCpos) (sq_nonneg L)
      have hstep3 : (C * L ^ 2) * ((rho S : ℝ) * P) ≤
          (C * L ^ 2) *
            ((201 * iterLog 1 (S : ℝ)) * ((2 : ℝ) ^ k * Rprod)) :=
        mul_le_mul_of_nonneg_left hstep2 hCL2nonneg
      have hCoeffNonneg : 0 ≤ 201 * (2 : ℝ) ^ k * C := by positivity
      have hCoeffP1Nonneg : 0 ≤ (201 * (2 : ℝ) ^ k * C) *
          iterLogProd (k + 1) S := mul_nonneg hCoeffNonneg hP1nonneg
      have hstep4 : (201 * (2 : ℝ) ^ k * C) * iterLogProd (k + 1) S * L ^ 2 ≤
          (201 * (2 : ℝ) ^ k * C) * iterLogProd (k + 1) S * B ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hCoeffP1Nonneg
      calc
        weight (k + 1) S = (rho S : ℝ) * weight k (rho S) := hRec
        _ ≤ (rho S : ℝ) * (C * P * L ^ 2) := hstep1
        _ = (C * L ^ 2) * ((rho S : ℝ) * P) := by ring
        _ ≤ (C * L ^ 2) *
              ((201 * iterLog 1 (S : ℝ)) * ((2 : ℝ) ^ k * Rprod)) := hstep3
        _ = (201 * (2 : ℝ) ^ k * C) * iterLogProd (k + 1) S * L ^ 2 := by
              rw [hShift]
              ring
        _ ≤ (201 * (2 : ℝ) ^ k * C) * iterLogProd (k + 1) S * B ^ 2 := hstep4
        _ = (201 * 4 * (2 : ℝ) ^ k * C) * iterLogProd (k + 1) S *
              (iterLog (k + 2) (S : ℝ)) ^ 2 := by
              dsimp [B]
              ring

theorem delta_le_iterLog_bound (k : ℕ) :
    ∃ c N0, 0 < c ∧ ∀ N ≥ N0,
      Erdos311.delta N ≤ Real.exp
        (-c * (N : ℝ) /
          (iterLogProd k N * (iterLog (k + 1) (N : ℝ)) ^ 2)) := by
  obtain ⟨c0, N0, hc0pos, hδ⟩ := delta_le_weight_bound k
  obtain ⟨C, hCpos, hEv⟩ := eventually_weight_le_iterLog_prod k
  obtain ⟨Nshape, hShape⟩ := Filter.eventually_atTop.1 hEv
  refine ⟨c0 / C, max (max N0 Nshape) 6, by positivity, ?_⟩
  intro N hN
  have hN0 : N0 ≤ N := by omega
  have hNshape : Nshape ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hdelta := hδ N hN0
  have hwpos : 0 < weight k N :=
    lt_of_lt_of_le zero_lt_one (weight_ge_one k hN6)
  have hshape := hShape N hNshape
  set D : ℝ := iterLogProd k N * (iterLog (k + 1) (N : ℝ)) ^ 2
  have hshapeD : weight k N ≤ C * D := by
    dsimp [D]
    rw [← mul_assoc]
    exact hshape
  have hDpos : 0 < D := by
    by_contra hnot
    have hDle : D ≤ 0 := le_of_not_gt hnot
    have hCDle : C * D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hCpos) hDle
    linarith
  have hdiv : (N : ℝ) / (C * D) ≤ (N : ℝ) / weight k N :=
    div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (N : ℝ))
      hwpos hshapeD
  have htarget : Real.exp (-c0 * ((N : ℝ) / weight k N)) ≤
      Real.exp (-(c0 / C) * (N : ℝ) / D) := by
    apply Real.exp_le_exp.mpr
    have hc0le : 0 ≤ c0 := le_of_lt hc0pos
    have hm := mul_le_mul_of_nonneg_left hdiv hc0le
    have heq2 : -(c0 / C) * (N : ℝ) / D =
        -c0 * ((N : ℝ) / (C * D)) := by
      field_simp [hCpos.ne', hDpos.ne']
    rw [heq2]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-c0 * (N : ℝ) / weight k N) := hdelta
    _ = Real.exp (-c0 * ((N : ℝ) / weight k N)) := by
          congr 1
          ring
    _ ≤ Real.exp (-(c0 / C) * (N : ℝ) / D) := htarget
    _ = Real.exp (-(c0 / C) * (N : ℝ) /
          (iterLogProd k N * (iterLog (k + 1) (N : ℝ)) ^ 2)) := by
          dsimp [D]

end Erdos311DeepRec



namespace Erdos311AllDepthFinal

open Erdos311DeepRec

/-- Unconditional all-depth hierarchy for Erdos 311: for every fixed depth k>=1,
delta(N) <= exp(-c_k N / (log N loglog N ... log^{(k)} N (log^{(k+1)} N)^2)). -/
theorem delta_le_all_iterLog_depths :
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, ∃ N0 : ℕ, 0 < c ∧ ∀ N : ℕ, N0 ≤ N →
      Erdos311.delta N ≤ Real.exp
        (-c * (N : ℝ) /
          (iterLogProd k N * (iterLog (k + 1) (N : ℝ)) ^ 2)) := by
  intro k hk
  exact delta_le_iterLog_bound k

end Erdos311AllDepthFinal

end Erdos311ResiduePool

namespace Erdos311

/-- For every depth `k ≥ 1` there are `c > 0` and `N₀` such that for every `N ≥ N₀`
`δ(N) ≤ exp(-c N / (log N · log log N ⋯ log^(k) N · (log^(k+1) N)²))`,
where `log^(j)` is the `j`-fold iterated logarithm. -/
theorem delta_le_exp_neg_div_iteratedLog :
    ∀ k : ℕ, 1 ≤ k → ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        delta N ≤ Real.exp (-c * (N : ℝ) /
          ((∏ j ∈ Finset.range k, iteratedLog (j + 1) (N : ℝ)) * (iteratedLog (k + 1) (N : ℝ)) ^ 2)) := by
  intro k hk
  obtain ⟨c, N₀, hc, h⟩ := _root_.Erdos311ResiduePool.Erdos311AllDepthFinal.delta_le_all_iterLog_depths k hk
  refine ⟨c, N₀, hc, fun N hN => ?_⟩
  have e : ∀ (j : ℕ) (x : ℝ), iteratedLog j x = _root_.Erdos311ResiduePool.Erdos311DeepRec.iterLog j x := by
    intro j; induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; simp only [iteratedLog, _root_.Erdos311ResiduePool.Erdos311DeepRec.iterLog, ih]
  have := h N hN
  simpa only [_root_.Erdos311ResiduePool.Erdos311DeepRec.iterLogProd, e] using this

/-- The case `k = 1`: there are `c > 0` and `N₀` such that
`δ(N) ≤ exp(-c N / (log N · (log log N)²))` for every `N ≥ N₀`. -/
theorem delta_le_exp_neg_div_log_mul_log_log_sq :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        delta N ≤ Real.exp (-c * (N : ℝ) /
          (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2)) := by
  obtain ⟨c, N₀, hc, h⟩ := delta_le_exp_neg_div_iteratedLog 1 le_rfl
  refine ⟨c, N₀, hc, fun N hN => ?_⟩
  have := h N hN
  simpa [iteratedLog] using this

end Erdos311
