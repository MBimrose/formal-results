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

/-!
# Erdős Problem 311: the bound with (log N)^2

First part of the proof: an exact representation of `1 - 1/lcm(1..S)` with denominators at most
`1000 S (log S)^2`, and the bound `delta N ≤ exp (-c * N / (log N) ^ 2)` that follows from it.
-/

@[expose] public section

namespace Erdos311

open Finset

/--
`delta N` is the minimal non-zero value of $\lvert 1-\sum_{n\in A}\frac{1}{n}\rvert$ as $A$
ranges over all subsets of $\{1,\ldots,N\}$. The empty set gives the value $1$, so the set
below is nonempty for every $N$.
-/
noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

/-- The iterated logarithm: `iteratedLog 0 x = x` and `iteratedLog (j + 1) x = log (iteratedLog j x)`. -/
noncomputable def iteratedLog : ℕ → ℝ → ℝ
  | 0, x => x
  | j + 1, x => Real.log (iteratedLog j x)

end Erdos311


/-!
# Local interval / pool residue lemma for Erdős 311

This file proves a self-contained version of the interval-recursion
`UniformInterval` lemma used in the structured-pool assembly.
-/

open scoped BigOperators

namespace Erdos311LocalPool

/-- The odd primes `3 ≤ q ≤ M`. -/
def oddPrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter Nat.Prime

/-- Product of the odd primes at most `M`. -/
def oddPrimeProd (M : ℕ) : ℕ :=
  ∏ q ∈ oddPrimes M, q

/-- Number of odd primes at most `M`. -/
def oddPrimeCount (M : ℕ) : ℕ :=
  (oddPrimes M).card

/-- The structured pool: `2^b` and `q * 2^b` with `q` an odd prime at most
`2Q-1` and `b ≤ log₂ Q`. -/
noncomputable def structuredPool (Q : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 Q + 1)).image (fun b => 2 ^ b)) ∪
    ((oddPrimes (2 * Q - 1)).biUnion fun q =>
      (Finset.range (Nat.log 2 Q + 1)).image (fun b => q * 2 ^ b))

/-! ## A small arithmetic helper for digits modulo a prime -/

lemma exists_mod_digit (d m N : ℕ) (hd : d.Prime) (hm : ¬ d ∣ m)
    (hN : m * (d - 1) ≤ N) :
    ∃ a < d, ∃ s : ℕ, N = d * s + m * a := by
  classical
  have : Fact d.Prime := ⟨hd⟩
  have hmd : (m : ZMod d) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hm h
  let a : ℕ := ((N : ZMod d) * ((m : ZMod d)⁻¹)).val
  have ha_lt : a < d := ZMod.val_lt _
  have ha_le : a ≤ d - 1 := Nat.le_pred_of_lt ha_lt
  have hma_le : m * a ≤ N := (Nat.mul_le_mul_left m ha_le).trans hN
  have ha_cast : (a : ZMod d) = (N : ZMod d) * ((m : ZMod d)⁻¹) :=
    ZMod.natCast_zmod_val _
  have hma : ((m * a : ℕ) : ZMod d) = (N : ZMod d) := by
    rw [Nat.cast_mul, ha_cast]
    rw [← mul_assoc, mul_comm (m : ZMod d) (N : ZMod d), mul_assoc]
    rw [mul_inv_cancel₀ hmd, mul_one]
  have hdvd_cast : ((N - m * a : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_sub hma_le]
    rw [hma, sub_self]
  have hdvd : d ∣ (N - m * a) :=
    (ZMod.natCast_eq_zero_iff (N - m * a) d).mp hdvd_cast
  refine ⟨a, ha_lt, (N - m * a) / d, ?_⟩
  have hdiv : d * ((N - m * a) / d) = N - m * a := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hdvd
  omega

/-! ## Stage recursion -/

structure Stage where
  P : ℕ
  A : ℕ
  B : ℕ
  count : ℕ
  deriving Repr

def baseStage (M : ℕ) : Stage :=
  { P := 15, A := 15, B := 5 * M, count := 2 }

def stepStage (M : ℕ) (s : Stage) (q : ℕ) : Stage :=
  let Tq := (M - (q - 1)) / q
  { P := s.P * q
    A := s.P * (q - 1) + q * s.A
    B := q * (s.B + Tq * s.P)
    count := s.count + 1 }

/-- `stageAfter M k` is the stage after processing the integers `7, ..., 6+k`. -/
def stageAfter (M : ℕ) : ℕ → Stage
  | 0 => baseStage M
  | k + 1 =>
      if Nat.Prime (7 + k) then
        stepStage M (stageAfter M k) (7 + k)
      else stageAfter M k

/-! ## Basic properties of the stage product and count -/

lemma stageAfter_P_count (M k : ℕ) :
    (stageAfter M k).P = 15 * ∏ p ∈ (Finset.Icc 7 (6 + k)).filter Nat.Prime, p ∧
    (stageAfter M k).count = 2 + ((Finset.Icc 7 (6 + k)).filter Nat.Prime).card := by
  have hIcc : ∀ k : ℕ, Finset.Icc 7 (6 + (k + 1)) =
      insert (7 + k) (Finset.Icc 7 (6 + k)) := by
    intro k
    ext x
    constructor
    · intro hx
      rw [Finset.mem_Icc] at hx
      by_cases hxq : x = 7 + k
      · subst hxq; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
    · intro hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · rw [Finset.mem_Icc] at hx
        exact ⟨hx.1, by omega⟩
  induction k with
  | zero =>
      simp [stageAfter, baseStage]
  | succ k ih =>
      rcases ih with ⟨hP, hC⟩
      have hnotmem : (7 + k) ∉ (Finset.Icc 7 (6 + k)).filter Nat.Prime := by
        simp
      by_cases hq : Nat.Prime (7 + k)
      · simp only [stageAfter, hq, if_true, stepStage]
        constructor
        · rw [hP, hIcc k, Finset.filter_insert, if_pos hq, Finset.prod_insert hnotmem]
          ring
        · rw [hC, hIcc k, Finset.filter_insert, if_pos hq,
            Finset.card_insert_of_notMem hnotmem]
          omega
      · simp only [stageAfter, hq, if_false]
        constructor
        · rw [hP, hIcc k, Finset.filter_insert, if_neg hq]
        · rw [hC, hIcc k, Finset.filter_insert, if_neg hq]


/-! ## Lower bound for the product of odd primes below a prime -/

lemma mul_ineq_helper (q p : ℕ) (hq : 11 ≤ q) (h2p : q + 1 ≤ 2 * p) :
    q - 1 ≤ p * (p - 1) := by
  have h4 : 4 * (q - 1) ≤ (q + 1) * (q - 1) := by
    have : 4 ≤ q + 1 := by omega
    exact Nat.mul_le_mul_right (q - 1) this
  have h2 : (q + 1) * (q - 1) ≤ (2 * p) * (2 * p - 2) := by
    apply Nat.mul_le_mul h2p
    omega
  have h3 : (2 * p) * (2 * p - 2) = 4 * (p * (p - 1)) := by
    have hp1 : 1 ≤ p := by omega
    have hsub : 2 * p - 2 = 2 * (p - 1) := by omega
    rw [hsub]
    ring
  have h5 : 4 * (q - 1) ≤ 4 * (p * (p - 1)) := by
    calc 4 * (q - 1) ≤ (q + 1) * (q - 1) := h4
      _ ≤ (2 * p) * (2 * p - 2) := h2
      _ = 4 * (p * (p - 1)) := h3
  omega

lemma oddPrimeProd_ge_pred (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) :
    q - 1 ≤ oddPrimeProd (q - 1) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq11 : q < 11
    · have hqeq7 : q = 7 := by
        by_contra hne
        have h8 : q ≠ 8 := by rintro rfl; norm_num [Nat.Prime] at hq
        have h9 : q ≠ 9 := by rintro rfl; norm_num [Nat.Prime] at hq
        have h10 : q ≠ 10 := by rintro rfl; norm_num [Nat.Prime] at hq
        omega
      subst hqeq7
      have hprod : oddPrimeProd 6 = 15 := by decide
      rw [hprod]
      norm_num
    · have hq11' : 11 ≤ q := by omega
      have hn0 : (q - 1) / 2 ≠ 0 := by omega
      obtain ⟨p, hp_prime, hnp, hple⟩ :=
        Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) hn0
      have hmod : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
      have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
      have h2p : q + 1 ≤ 2 * p := by omega
      have hple' : p ≤ q - 1 := by omega
      have hp_lt : p < q := by omega
      have hp7 : 7 ≤ p := by
        have hp6 : 6 ≤ p := by omega
        by_contra hlt
        have hp_eq6 : p = 6 := by omega
        subst hp_eq6
        norm_num [Nat.Prime] at hp_prime
      have ihp : p - 1 ≤ oddPrimeProd (p - 1) := ih p hp_lt hp_prime hp7
      have hp_mem : p ∈ oddPrimes (q - 1) := by
        rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hp_prime⟩
      have hsubset : oddPrimes (p - 1) ⊆ oddPrimes (q - 1) := by
        intro x hx
        rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
      have hp_notmem : p ∉ oddPrimes (p - 1) := by
        rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
        omega
      have hprod_insert : (∏ x ∈ insert p (oddPrimes (p - 1)), x) ≤
          oddPrimeProd (q - 1) := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hp_mem
          · exact hsubset hx
        · intro x hx hxnot
          rw [oddPrimes, Finset.mem_filter] at hx
          exact hx.2.one_le
      have hprod_eq : (∏ x ∈ insert p (oddPrimes (p - 1)), x) =
          p * oddPrimeProd (p - 1) := by
        rw [Finset.prod_insert hp_notmem]
        rfl
      have hpge : q - 1 ≤ p * (p - 1) := mul_ineq_helper q p hq11' h2p
      calc
        q - 1 ≤ p * (p - 1) := hpge
        _ ≤ p * oddPrimeProd (p - 1) := Nat.mul_le_mul_left p ihp
        _ = ∏ x ∈ insert p (oddPrimes (p - 1)), x := hprod_eq.symm
        _ ≤ oddPrimeProd (q - 1) := hprod_insert

/-! ## The cost/left-endpoint invariant -/

lemma step_A_bound (q P A c : ℕ) (hq1 : 1 ≤ q) (hc : 2 ≤ c)
    (hA : A ≤ (c - 1) * P) :
    P * (q - 1) + q * A ≤ ((c + 1) - 1) * (P * q) := by
  have hc1 : (c + 1) - 1 = c := by omega
  rw [hc1]
  have hqA : q * A ≤ q * ((c - 1) * P) := Nat.mul_le_mul_left q hA
  have hsum : P * (q - 1) + q * A ≤ P * (q - 1) + q * ((c - 1) * P) :=
    Nat.add_le_add_left hqA _
  have heq : P * (q - 1) + q * ((c - 1) * P) = P * (q * c - 1) := by
    have hqc : q * c - 1 = (q - 1) + q * (c - 1) := by
      have hqc' : q * c = q + q * (c - 1) := by
        have hc' : c = 1 + (c - 1) := by omega
        conv_lhs => rw [hc']
        ring
      calc q * c - 1 = (q + q * (c - 1)) - 1 := by rw [hqc']
        _ = (q - 1) + q * (c - 1) := by omega
    rw [hqc]
    ring
  have hle : P * (q * c - 1) ≤ c * (P * q) := by
    have hsub : q * c - 1 ≤ q * c := Nat.sub_le _ _
    calc P * (q * c - 1) ≤ P * (q * c) := Nat.mul_le_mul_left P hsub
      _ = c * (P * q) := by ring
  calc P * (q - 1) + q * A ≤ P * (q - 1) + q * ((c - 1) * P) := hsum
    _ = P * (q * c - 1) := heq
    _ ≤ c * (P * q) := hle

lemma stageAfter_A_bound (M k : ℕ) :
    (stageAfter M k).A ≤ ((stageAfter M k).count - 1) * (stageAfter M k).P := by
  induction k with
  | zero =>
      simp [stageAfter, baseStage]
  | succ k ih =>
      have hpc := stageAfter_P_count M k
      rcases hpc with ⟨hP, hC⟩
      by_cases hq : Nat.Prime (7 + k)
      · simp only [stageAfter, hq, if_true, stepStage]
        have hc : 2 ≤ (stageAfter M k).count := by
          rw [hC]
          omega
        have hq1 : 1 ≤ 7 + k := by omega
        have := step_A_bound (7 + k) (stageAfter M k).P (stageAfter M k).A
          (stageAfter M k).count hq1 hc ih
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      · simp only [stageAfter, hq, if_false]
        exact ih



/-! ## Product split and stage product identification -/

lemma oddPrimes_base_union (k : ℕ) :
    oddPrimes (6 + k) = {3, 5} ∪ (Finset.Icc 7 (6 + k)).filter Nat.Prime := by
  ext x
  simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx3, hxle⟩, hxp⟩
    by_cases hx7 : 7 ≤ x
    · exact Or.inr ⟨⟨hx7, hxle⟩, hxp⟩
    · have hx6 : x ≤ 6 := by omega
      have hx46 : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
      rcases hx46 with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · norm_num [Nat.Prime] at hxp
      · exact Or.inl (Or.inr rfl)
      · norm_num [Nat.Prime] at hxp
  · rintro ((rfl | rfl) | hx)
    · exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
    · exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
    · exact ⟨⟨by omega, hx.1.2.trans (by omega)⟩, hx.2⟩

lemma oddPrimeProd_base_mul (k : ℕ) :
    oddPrimeProd (6 + k) = 15 * ∏ p ∈ (Finset.Icc 7 (6 + k)).filter Nat.Prime, p := by
  unfold oddPrimeProd
  rw [oddPrimes_base_union k]
  have hdisj : Disjoint ({3, 5} : Finset ℕ) ((Finset.Icc 7 (6 + k)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rw [Finset.mem_filter, Finset.mem_Icc] at hx2
    rcases hx1 with rfl | rfl <;> omega
  rw [Finset.prod_union hdisj]
  have hp : (∏ p ∈ ({3,5} : Finset ℕ), p) = 15 := by decide
  rw [hp]

lemma stageAfter_P_eq_oddPrimeProd (M k : ℕ) :
    (stageAfter M k).P = oddPrimeProd (6 + k) := by
  rw [stageAfter_P_count M k |>.1, ← oddPrimeProd_base_mul k]

/-! ## Parity and size of the stage product -/

lemma oddPrimeProd_odd (n : ℕ) : Odd (oddPrimeProd n) := by
  unfold oddPrimeProd
  apply Finset.prod_induction (p := fun x => Odd x) (fun x => x)
  · intro a b ha hb; exact ha.mul hb
  · exact odd_one
  · intro x hx
    rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc] at hx
    have hx2 : x ≠ 2 := by omega
    exact hx.2.odd_of_ne_two hx2

lemma oddPrimeProd_ge_self (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) :
    q ≤ oddPrimeProd (q - 1) := by
  have h1 : q - 1 ≤ oddPrimeProd (q - 1) := oddPrimeProd_ge_pred q hq hq7
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hPodd : Odd (oddPrimeProd (q - 1)) := oddPrimeProd_odd (q - 1)
  have hqm : q % 2 = 1 := Nat.odd_iff.mp hqodd
  have hPm : oddPrimeProd (q - 1) % 2 = 1 := Nat.odd_iff.mp hPodd
  omega

/-! ## Counting primes above `Q` up to `2Q-1` -/

lemma prime_tail_card_le (k N : ℕ) (hk : 4 ≤ k) (hN : N ≤ 4 * k - 1) :
    ((Finset.Icc (2 * k + 1) N).filter Nat.Prime).card ≤ k := by
  let S := (Finset.Icc (2 * k + 1) N).filter Nat.Prime
  let T := Finset.Icc k (2 * k - 1)
  have hcard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun q => (q - 1) / 2)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hq2 : q ≠ 2 := by omega
      have hodd : q % 2 = 1 := by
        obtain ⟨t, ht⟩ := hq.2.odd_of_ne_two hq2
        rw [show q = 2*t+1 by omega]; omega
      have hqeq : q = 2 * ((q - 1)/2) + 1 := by omega
      change k ≤ (q - 1) / 2 ∧ (q - 1) / 2 ≤ 2 * k - 1
      constructor <;> omega
    · intro q1 hq1 q2 hq2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq1 hq2
      have hq1eq : q1 = 2 * ((q1 - 1)/2) + 1 := by
        have hq12 : q1 ≠ 2 := by omega
        have hodd : q1 % 2 = 1 := by
          obtain ⟨t, ht⟩ := hq1.2.odd_of_ne_two hq12
          rw [show q1 = 2*t+1 by omega]; omega
        omega
      have hq2eq : q2 = 2 * ((q2 - 1)/2) + 1 := by
        have hq22 : q2 ≠ 2 := by omega
        have hodd : q2 % 2 = 1 := by
          obtain ⟨t, ht⟩ := hq2.2.odd_of_ne_two hq22
          rw [show q2 = 2*t+1 by omega]; omega
        omega
      dsimp at heq
      omega
  have hTc : T.card = k := by
    dsimp [T]
    rw [Nat.card_Icc]
    omega
  show S.card ≤ k
  omega

/-! ## Length estimates for one stage -/

lemma step_len_ge_mul (M q P A B : ℕ) (hq1 : 1 ≤ q) (hP1 : 1 ≤ P)
    (hAB : A ≤ B) (hTq : 1 ≤ (M - (q - 1)) / q) (hPq : q - 1 ≤ P) :
    let Tq := (M - (q - 1)) / q
    let A' := P * (q - 1) + q * A
    let B' := q * (B + Tq * P)
    q * (B - A + 1) ≤ B' - A' + 1 := by
  intro Tq A' B'
  set T := Tq
  have hTA : A' ≤ B' := by
    dsimp [A', B', T]
    have hTmul : q ≤ q * T := Nat.le_mul_of_pos_right q hTq
    have hPqle : P * (q - 1) ≤ (q * T) * P := by
      calc P * (q - 1) ≤ P * q := Nat.mul_le_mul_left P (by omega)
        _ = q * P := by ring
        _ ≤ (q * T) * P := Nat.mul_le_mul_right P hTmul
    have h2 : q * A ≤ q * B := Nat.mul_le_mul_left q hAB
    calc P * (q - 1) + q * A ≤ (q * T) * P + q * B := Nat.add_le_add hPqle h2
      _ = q * (B + T * P) := by ring
  have hcastL : ((q * (B - A + 1) : ℕ) : ℤ) =
      (q:ℤ) * ((B:ℤ) - (A:ℤ) + 1) := by
    have hBA : B - A + 1 = B + 1 - A := by omega
    rw [hBA, Nat.cast_mul, Nat.cast_sub (by omega : A ≤ B + 1)]
    push_cast
    ring
  have hcastR : ((B' - A' + 1 : ℕ) : ℤ) =
      (B':ℤ) - (A':ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : A' ≤ B')]
    push_cast
    ring
  rw [← Nat.cast_le (α := ℤ), hcastL, hcastR]
  dsimp [A', B', T]
  have hqsub : ((q - 1 : ℕ) : ℤ) = (q:ℤ) - 1 := by
    rw [Nat.cast_sub hq1]
    simp
  have hTq' : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hTq
  have hPq' : (q : ℤ) - 1 ≤ (P : ℤ) := by exact_mod_cast hPq
  have hq' : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
  have hP' : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP1
  have hAB' : (A : ℤ) ≤ (B : ℤ) := by exact_mod_cast hAB
  rw [hqsub]
  have hnonneg : 0 ≤ (q:ℤ) * ((T:ℤ) - 1) * (P:ℤ) + ((P:ℤ) - ((q:ℤ) - 1)) := by
    have h1 : 0 ≤ (q:ℤ) * ((T:ℤ) - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (q:ℤ) * ((T:ℤ) - 1) * (P:ℤ) := mul_nonneg h1 (by linarith)
    linarith
  linarith

lemma step_len_tail (q P A B D : ℕ) (hq1 : 1 ≤ q) (hPq : q ≤ P)
    (hAB : A ≤ B) (hD : 15 ≤ D)
    (hpot : P * D ≤ 15 * (B - A + 1)) :
    q * P * (D - 15) ≤ 15 * (q * B - (P * (q - 1) + q * A) + 1) := by
  set L : ℕ := B - A + 1 with hLdef
  have hAadd : A + (B - A) = B := Nat.add_sub_of_le hAB
  have hAL : A + L = B + 1 := by rw [hLdef]; omega
  have hLB : B = A + L - 1 := by omega
  have hL1 : 1 ≤ L := by omega
  have hPL : P ≤ L := by
    have hstep : P * 15 ≤ 15 * L := by
      have h1 : P * 15 ≤ P * D := Nat.mul_le_mul_left P hD
      calc P * 15 ≤ P * D := h1
        _ ≤ 15 * L := by simpa [hLdef] using hpot
    rw [mul_comm P 15] at hstep
    exact Nat.le_of_mul_le_mul_left hstep (by omega)
  have hLq : q ≤ L := le_trans hPq hPL
  have hA'leB' : P * (q - 1) + q * A ≤ q * B := by
    rw [hLB]
    have h1 : P * (q - 1) ≤ L * (q - 1) := Nat.mul_le_mul_right _ hPL
    have h2 : L * (q - 1) ≤ q * (L - 1) := by
      have hL1' : L * (q - 1) = L * q - L := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hq1' : q * (L - 1) = q * L - q := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hL1', hq1', mul_comm L q]
      exact Nat.sub_le_sub_left hLq (q * L)
    have h3 : q * (L - 1) + q * A = q * (A + L - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    calc P * (q - 1) + q * A ≤ q * (L - 1) + q * A :=
          Nat.add_le_add_right (le_trans h1 h2) _
      _ = q * (A + L - 1) := h3
  have hcastL : ((q * P * (D - 15) : ℕ) : ℤ) =
      (q : ℤ) * (P : ℤ) * ((D : ℤ) - 15) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hD]
    push_cast
    ring
  have hcastR : ((15 * (q * B - (P * (q - 1) + q * A) + 1) : ℕ) : ℤ) =
      15 * ((q : ℤ) * (B : ℤ) - ((P : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * (A : ℤ)) + 1) := by
    have hqsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub hq1]; simp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hA'leB']
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hqsub]
    push_cast
    ring
  rw [← Nat.cast_le (α := ℤ), hcastL, hcastR]
  have hq' : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
  have hPq' : (q : ℤ) ≤ (P : ℤ) := by exact_mod_cast hPq
  have hAB' : (A : ℤ) ≤ (B : ℤ) := by exact_mod_cast hAB
  have hD' : (15 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hpot' : (P : ℤ) * (D : ℤ) ≤ 15 * ((B : ℤ) - (A : ℤ) + 1) := by
    have hLcast : ((B - A + 1 : ℕ) : ℤ) = (B : ℤ) - (A : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hAB]; push_cast; ring
    have h' : ((P * D : ℕ) : ℤ) ≤ ((15 * (B - A + 1) : ℕ) : ℤ) := by exact_mod_cast hpot
    rw [Nat.cast_mul, Nat.cast_mul, hLcast] at h'
    exact h'
  have hmain : (q : ℤ) * (P : ℤ) * ((D : ℤ) - 15) ≤
      15 * ((q : ℤ) * (B : ℤ) - ((P : ℤ) * ((q : ℤ) - 1) + (q : ℤ) * (A : ℤ)) + 1) := by
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ (q:ℤ)) (by linarith : (0:ℤ) ≤ (P:ℤ)),
               mul_nonneg (by linarith : (0:ℤ) ≤ (q:ℤ)-1) (by linarith : (0:ℤ) ≤ (P:ℤ)),
               mul_nonneg (by linarith : (0:ℤ) ≤ (B:ℤ)-(A:ℤ)) (by linarith : (0:ℤ) ≤ (D:ℤ)-15)]
  exact hmain


/-! ## The descending potential for the length bound -/

def stageD (Q k : ℕ) : ℕ :=
  10 * Q - 19 - 15 * ((Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime).card

lemma stageD_ge_16 (Q A k : ℕ) (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hk : 6 + k ≤ 2 * Q - 1) : 16 ≤ stageD Q k := by
  have hA3 : 3 ≤ A := by
    by_contra h
    have hA : A = 0 ∨ A = 1 ∨ A = 2 := by omega
    rcases hA with rfl | rfl | rfl
    · norm_num at hQpow; omega
    · norm_num at hQpow; omega
    · norm_num at hQpow; omega
  let s : ℕ := 2 ^ (A - 1)
  have hAeq : A = (A - 1) + 1 := by omega
  have hpow : 2 ^ A = 2 * 2 ^ (A - 1) := by
    conv_lhs => rw [hAeq]
    rw [pow_succ]
    ring
  have hQ2 : Q = 2 * s := by
    rw [hQpow, hpow]
  by_cases hQeq8 : Q = 8
  · have hsub : (Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime ⊆
        (Finset.Icc 9 15).filter Nat.Prime := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      rw [hQeq8] at hx
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    have hcard2 : ((Finset.Icc 9 15).filter Nat.Prime).card = 2 := by decide
    have hle2 : ((Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime).card ≤ 2 := by
      calc ((Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime).card
          ≤ ((Finset.Icc 9 15).filter Nat.Prime).card := Finset.card_le_card hsub
        _ = 2 := hcard2
    simp only [stageD]
    omega
  · have hA4 : 4 ≤ A := by
      by_contra h
      have hAeq3 : A = 3 := by omega
      have hQ8' : Q = 8 := by rw [hQpow, hAeq3]; norm_num
      exact hQeq8 hQ8'
    have hs8 : 8 ≤ s := by
      have hsub : A - 1 = 3 + (A - 4) := by omega
      dsimp [s]
      rw [hsub, pow_add]
      have hpos : 1 ≤ 2 ^ (A - 4) := Nat.pow_pos (by norm_num)
      nlinarith
    have hN : 6 + k ≤ 4 * s - 1 := by omega
    have hcard := prime_tail_card_le s (6 + k) (by omega) hN
    rw [← hQ2] at hcard
    simp only [stageD]
    omega


lemma oddPrimeProd_pos (n : ℕ) : 0 < oddPrimeProd n := by
  unfold oddPrimeProd
  apply Finset.prod_pos
  intro p hp
  rw [oddPrimes, Finset.mem_filter] at hp
  exact hp.2.pos

lemma tail_card_succ (Q k : ℕ) (hqle : Q + 1 ≤ 7 + k) :
    ((Finset.Icc (Q + 1) (6 + (k + 1))).filter Nat.Prime).card =
      ((Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime).card +
        (if Nat.Prime (7 + k) then 1 else 0) := by
  have hIcc : Finset.Icc (Q + 1) (6 + (k + 1)) =
      insert (7 + k) (Finset.Icc (Q + 1) (6 + k)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_cases hxq : x = 7 + k
      · exact Or.inl hxq
      · exact Or.inr ⟨hx1, by omega⟩
    · rintro (rfl | ⟨hx1, hx2⟩)
      · exact ⟨hqle, by omega⟩
      · exact ⟨hx1, by omega⟩
  have hnotmem : (7 + k) ∉ (Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime := by
    intro h
    rw [Finset.mem_filter, Finset.mem_Icc] at h
    omega
  rw [hIcc]
  by_cases hp : Nat.Prime (7 + k)
  · simp only [hp, if_true]
    rw [Finset.filter_insert, if_pos hp, Finset.card_insert_of_notMem hnotmem]
  · simp only [hp, if_false]
    rw [Finset.filter_insert, if_neg hp]
    omega

lemma stageD_succ_of_le_Q (Q k : ℕ) (hqQ : 7 + k ≤ Q) :
    stageD Q (k + 1) = stageD Q k := by
  have h1 : (Finset.Icc (Q + 1) (6 + (k + 1))).filter Nat.Prime = ∅ := by
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  have h2 : (Finset.Icc (Q + 1) (6 + k)).filter Nat.Prime = ∅ := by
    rw [Finset.Icc_eq_empty (by omega)]
    simp
  simp [stageD, h1, h2]

lemma stageD_succ_eq (Q k : ℕ) (hqle : Q + 1 ≤ 7 + k)
    (hD : 16 ≤ stageD Q k) :
    stageD Q (k + 1) = stageD Q k - (if Nat.Prime (7 + k) then 15 else 0) := by
  have hcard := tail_card_succ Q k hqle
  by_cases hp : Nat.Prime (7 + k)
  · simp only [hp, if_true] at hcard ⊢
    simp only [stageD] at hD ⊢
    omega
  · simp only [hp, if_false] at hcard ⊢
    simp only [stageD]
    omega


lemma step_tail_A_le_B (q P A B D : ℕ) (hq1 : 1 ≤ q) (hPq : q ≤ P)
    (hAB : A ≤ B) (hD : 15 ≤ D)
    (hpot : P * D ≤ 15 * (B - A + 1)) :
    P * (q - 1) + q * A ≤ q * B := by
  set L : ℕ := B - A + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have hPL : P ≤ L := by
    have hstep : P * 15 ≤ 15 * L := by
      have h1 : P * 15 ≤ P * D := Nat.mul_le_mul_left P hD
      calc P * 15 ≤ P * D := h1
        _ ≤ 15 * L := by simpa [hLdef] using hpot
    rw [mul_comm P 15] at hstep
    exact Nat.le_of_mul_le_mul_left hstep (by omega)
  have hLq : q ≤ L := le_trans hPq hPL
  have hLB : B = A + L - 1 := by omega
  rw [hLB]
  have h1 : P * (q - 1) ≤ L * (q - 1) := Nat.mul_le_mul_right _ hPL
  have h2 : L * (q - 1) ≤ q * (L - 1) := by
    have hL1' : L * (q - 1) = L * q - L := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hq1' : q * (L - 1) = q * L - q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hL1', hq1', mul_comm L q]
    exact Nat.sub_le_sub_left hLq (q * L)
  have h3 : q * (L - 1) + q * A = q * (A + L - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  calc P * (q - 1) + q * A ≤ q * (L - 1) + q * A :=
        Nat.add_le_add_right (le_trans h1 h2) _
    _ = q * (A + L - 1) := h3


lemma stageAfter_len_invariant (Q A k : ℕ) (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q) :
    ∀ (hk : 6 + k ≤ 2 * Q - 1),
      (stageAfter (2 * Q - 1) k).A ≤ (stageAfter (2 * Q - 1) k).B ∧
      (stageAfter (2 * Q - 1) k).P * stageD Q k ≤
        15 * ((stageAfter (2 * Q - 1) k).B - (stageAfter (2 * Q - 1) k).A + 1) := by
  induction k with
  | zero =>
      intro hk
      constructor
      · simp only [stageAfter, baseStage]
        omega
      · have hempty : (Finset.Icc (Q + 1) 6).filter Nat.Prime = ∅ := by
          rw [Finset.Icc_eq_empty (by omega)]
          simp
        simp only [stageAfter, baseStage, stageD, hempty, Finset.card_empty, mul_zero,
          Nat.sub_zero]
        omega
  | succ k ih =>
      intro hk
      have hkold : 6 + k ≤ 2 * Q - 1 := by omega
      have ihk := ih hkold
      rcases ihk with ⟨hAB, hpot⟩
      have hD16 := stageD_ge_16 Q A k hQpow hQ8 hkold
      let M : ℕ := 2 * Q - 1
      have hP_eq : (stageAfter M k).P = oddPrimeProd (6 + k) :=
        stageAfter_P_eq_oddPrimeProd M k
      have hPpos : 1 ≤ (stageAfter M k).P := by
        rw [hP_eq]
        exact oddPrimeProd_pos (6 + k)
      change (stageAfter M (k + 1)).A ≤ (stageAfter M (k + 1)).B ∧
        (stageAfter M (k + 1)).P * stageD Q (k + 1) ≤
          15 * ((stageAfter M (k + 1)).B - (stageAfter M (k + 1)).A + 1)
      by_cases hqQ : 7 + k ≤ Q
      · by_cases hqprime : Nat.Prime (7 + k)
        · simp only [stageAfter, hqprime, if_true, stepStage]
          have hqpos : 0 < 7 + k := by omega
          have hTq : 1 ≤ (M - ((7 + k) - 1)) / (7 + k) := by
            rw [Nat.le_div_iff_mul_le hqpos]
            omega
          have hqP : 7 + k ≤ (stageAfter M k).P := by
            rw [hP_eq]
            have h1 := oddPrimeProd_ge_self (7 + k) hqprime (by omega)
            have hsub : 7 + k - 1 = 6 + k := by omega
            rwa [hsub] at h1
          have hqsubP : (7 + k) - 1 ≤ (stageAfter M k).P := by omega
          have hlen := step_len_ge_mul M (7 + k) (stageAfter M k).P
            (stageAfter M k).A (stageAfter M k).B (by omega) hPpos hAB hTq hqsubP
          dsimp only at hlen
          have hDnew : stageD Q (k + 1) = stageD Q k := stageD_succ_of_le_Q Q k hqQ
          constructor
          · have hL1 : 1 ≤ (stageAfter M k).B - (stageAfter M k).A + 1 := by omega
            have hqbig : 7 ≤ 7 + k := by omega
            have hprod7 : 7 ≤ (7 + k) * ((stageAfter M k).B - (stageAfter M k).A + 1) := by
              have := Nat.mul_le_mul hqbig hL1
              simpa using this
            have hnewL : 7 ≤ (7 + k) * ((stageAfter M k).B + ((M - ((7 + k) - 1)) / (7 + k)) * (stageAfter M k).P) -
                ((stageAfter M k).P * ((7 + k) - 1) + (7 + k) * (stageAfter M k).A) + 1 :=
              le_trans hprod7 hlen
            omega
          · rw [hDnew]
            have hconv : ((stageAfter M k).P * (7 + k)) * stageD Q k =
                (7 + k) * ((stageAfter M k).P * stageD Q k) := by ring
            rw [hconv]
            calc (7 + k) * ((stageAfter M k).P * stageD Q k)
                ≤ (7 + k) * (15 * ((stageAfter M k).B - (stageAfter M k).A + 1)) :=
                  Nat.mul_le_mul_left _ hpot
              _ = 15 * ((7 + k) * ((stageAfter M k).B - (stageAfter M k).A + 1)) := by ring
              _ ≤ 15 * ((7 + k) * ((stageAfter M k).B + ((M - ((7 + k) - 1)) / (7 + k)) * (stageAfter M k).P) -
                    ((stageAfter M k).P * ((7 + k) - 1) + (7 + k) * (stageAfter M k).A) + 1) :=
                  Nat.mul_le_mul_left 15 hlen
        · simp only [stageAfter, hqprime, if_false]
          rw [stageD_succ_of_le_Q Q k hqQ]
          exact ⟨hAB, hpot⟩
      · have hqle : Q + 1 ≤ 7 + k := by omega
        by_cases hqprime : Nat.Prime (7 + k)
        · simp only [stageAfter, hqprime, if_true, stepStage]
          have hTq0 : (M - ((7 + k) - 1)) / (7 + k) = 0 := by
            apply Nat.div_eq_of_lt
            omega
          have hqP : 7 + k ≤ (stageAfter M k).P := by
            rw [hP_eq]
            have h1 := oddPrimeProd_ge_self (7 + k) hqprime (by omega)
            have hsub : 7 + k - 1 = 6 + k := by omega
            rwa [hsub] at h1
          have hDnew : stageD Q (k + 1) = stageD Q k - 15 := by
            have h := stageD_succ_eq Q k hqle hD16
            simpa [hqprime] using h
          have hlen := step_len_tail (7 + k) (stageAfter M k).P
            (stageAfter M k).A (stageAfter M k).B (stageD Q k) (by omega) hqP hAB (by omega) hpot
          have hAB' := step_tail_A_le_B (7 + k) (stageAfter M k).P
            (stageAfter M k).A (stageAfter M k).B (stageD Q k) (by omega) hqP hAB (by omega) hpot
          simp only [hTq0, Nat.zero_mul, Nat.add_zero]
          rw [hDnew]
          constructor
          · exact hAB'
          · have hconv : ((stageAfter M k).P * (7 + k)) * (stageD Q k - 15) =
                (7 + k) * (stageAfter M k).P * (stageD Q k - 15) := by ring
            rw [hconv]
            exact hlen
        · simp only [stageAfter, hqprime, if_false]
          rw [stageD_succ_eq Q k hqle hD16]
          simp only [hqprime, if_false, Nat.sub_zero]
          exact ⟨hAB, hpot⟩


lemma stageAfter_len_ge_P (Q A k : ℕ) (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hk : 6 + k ≤ 2 * Q - 1) :
    (stageAfter (2 * Q - 1) k).P ≤
      (stageAfter (2 * Q - 1) k).B - (stageAfter (2 * Q - 1) k).A + 1 := by
  have hinv := stageAfter_len_invariant Q A k hQpow hQ8 hk
  rcases hinv with ⟨hAB, hpot⟩
  have hD := stageD_ge_16 Q A k hQpow hQ8 hk
  set P : ℕ := (stageAfter (2 * Q - 1) k).P
  set L : ℕ := (stageAfter (2 * Q - 1) k).B - (stageAfter (2 * Q - 1) k).A + 1
  have h16 : P * 16 ≤ 15 * L := by
    have h1 : P * 16 ≤ P * stageD Q k := Nat.mul_le_mul_left P hD
    have h2 : P * stageD Q k ≤ 15 * L := by simpa [P, L] using hpot
    exact le_trans h1 h2
  show P ≤ L
  omega

lemma exists_top_digit (A B P M T : ℕ) (hP : 0 < P) (hAB : A ≤ B)
    (hL : P ≤ B - A + 1) (hTlo : A ≤ T) (hThi : T ≤ B + M * P) :
    ∃ a0 : ℕ, a0 ≤ M ∧ A ≤ T - P * a0 ∧ T - P * a0 ≤ B ∧
      T = (T - P * a0) + P * a0 := by
  by_cases hTB : T ≤ B
  · refine ⟨0, by omega, ?_, by simpa using hTB, by simp⟩
    simpa using hTlo
  · have hX : 1 ≤ T - B := by omega
    let X : ℕ := T - B
    let Y : ℕ := X + P - 1
    let a0 : ℕ := Y / P
    have hYdef : Y = X + P - 1 := rfl
    have ha0def : a0 = Y / P := rfl
    have hdivmod : P * a0 + Y % P = Y := Nat.div_add_mod Y P
    have hmodlt : Y % P < P := Nat.mod_lt Y hP
    have hXle : X ≤ P * a0 := by
      have : Y % P ≤ P - 1 := by omega
      omega
    have hPale : P * a0 ≤ Y := by omega
    have hXp : X ≤ M * P := by
      have h1 : T - B ≤ M * P := by omega
      simpa [X] using h1
    have hYle' : Y ≤ M * P + P - 1 := by
      dsimp [Y]
      omega
    have ha0le : a0 ≤ M := by
      rw [ha0def, Nat.div_le_iff_le_mul hP]
      exact hYle'
    have hTeq : T = B + X := by
      dsimp [X]
      omega
    have hBge : A ≤ B - P + 1 := by omega
    have hBlarge : P - 1 ≤ B := by omega
    have hYeq : Y = X + (P - 1) := by dsimp [Y]; omega
    have hPale' : P * a0 ≤ X + (P - 1) := by rw [← hYeq]; exact hPale
    have hTge : P * a0 ≤ T := by omega
    have hHle : T - P * a0 ≤ B := by omega
    have hHge : A ≤ T - P * a0 := by omega
    refine ⟨a0, ha0le, hHge, hHle, ?_⟩
    omega


lemma sum_bits_eq (A c : ℕ) (hc : c < 2 ^ (A + 1)) :
    (∑ k ∈ Finset.range (A + 1), ((c / 2 ^ k) % 2) * 2 ^ k) = c := by
  induction A generalizing c with
  | zero =>
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with rfl | rfl <;> norm_num
  | succ A ih =>
      rw [Finset.sum_range_succ']
      have h0 : ((c / 2 ^ 0) % 2) * 2 ^ 0 = c % 2 := by norm_num
      rw [h0]
      have hshift : ∀ k ∈ Finset.range (A + 1),
          ((c / 2 ^ (k + 1)) % 2) * 2 ^ (k + 1) =
            2 * (((c / 2) / 2 ^ k) % 2 * 2 ^ k) := by
        intro k hk
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [pow_succ]
          ring
        rw [hpow]
        have hdiv : c / (2 * 2 ^ k) = (c / 2) / 2 ^ k := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv]
        ring
      rw [Finset.sum_congr rfl hshift]
      rw [← Finset.mul_sum]
      have hcdiv : c / 2 < 2 ^ (A + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        have hpow : 2 ^ (A + 1) * 2 = 2 ^ (A + 1 + 1) :=
          (pow_succ 2 (A + 1)).symm
        rw [hpow]
        simpa [Nat.add_assoc] using hc
      rw [ih (c / 2) hcdiv]
      have hcd : c % 2 + 2 * (c / 2) = c := Nat.mod_add_div c 2
      omega


lemma odd_not_two_dvd {q : ℕ} (hq : Odd q) : ¬ 2 ∣ q := by
  rcases hq with ⟨k, hk⟩
  rintro ⟨m, hm⟩
  omega

lemma odd_mul_pow_eq {q r b c : ℕ} (hq : Odd q) (hr : Odd r)
    (h : q * 2 ^ b = r * 2 ^ c) : q = r ∧ b = c := by
  induction b generalizing r c with
  | zero =>
      cases c with
      | zero =>
          simp at h
          exact ⟨h, rfl⟩
      | succ c =>
          exfalso
          have hdiv : 2 ∣ 2 ^ (c + 1) := by
            refine ⟨2 ^ c, ?_⟩
            rw [pow_succ]
            ring
          have h2 : 2 ∣ r * 2 ^ (c + 1) := dvd_mul_of_dvd_right hdiv r
          simp at h
          rw [← h] at h2
          exact odd_not_two_dvd hq h2
  | succ b ih =>
      cases c with
      | zero =>
          exfalso
          have hdiv : 2 ∣ 2 ^ (b + 1) := by
            refine ⟨2 ^ b, ?_⟩
            rw [pow_succ]
            ring
          have h2 : 2 ∣ q * 2 ^ (b + 1) := dvd_mul_of_dvd_right hdiv q
          simp at h
          rw [h] at h2
          exact odd_not_two_dvd hr h2
      | succ c =>
          have hqpow : q * 2 ^ (b + 1) = 2 * (q * 2 ^ b) := by
            rw [pow_succ]
            ring
          have hrpow : r * 2 ^ (c + 1) = 2 * (r * 2 ^ c) := by
            rw [pow_succ]
            ring
          rw [hqpow, hrpow] at h
          have hcancel : q * 2 ^ b = r * 2 ^ c :=
            Nat.mul_left_cancel (by norm_num : 0 < 2) h
          rcases ih hr hcancel with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

noncomputable def poolBits (Q A : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (((insert 1 (oddPrimes (2 * Q - 1))) ×ˢ Finset.range (A + 1)).filter
    (fun qk : ℕ × ℕ => (c qk.1 / 2 ^ qk.2) % 2 = 1)).image
    (fun qk => qk.1 * 2 ^ (A - qk.2))

lemma odd_of_mem_insert_one (M q : ℕ) (hq : q ∈ insert 1 (oddPrimes M)) : Odd q := by
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · exact ⟨0, rfl⟩
  · rw [oddPrimes, Finset.mem_filter] at hq'
    have hqge : 3 ≤ q := (Finset.mem_Icc.mp hq'.1).1
    exact hq'.2.odd_iff.mpr hqge

lemma poolBits_map_injOn (Q A : ℕ) :
    Set.InjOn (fun qk : ℕ × ℕ => qk.1 * 2 ^ (A - qk.2))
      (((insert 1 (oddPrimes (2 * Q - 1))) ×ˢ Finset.range (A + 1)) :
        Finset (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
  have hqx : Odd x.1 := odd_of_mem_insert_one (2 * Q - 1) x.1 hx.1
  have hqy : Odd y.1 := odd_of_mem_insert_one (2 * Q - 1) y.1 hy.1
  have hxle : x.2 ≤ A := by omega
  have hyle : y.2 ≤ A := by omega
  rcases odd_mul_pow_eq hqx hqy hxy with ⟨hq, hpow⟩
  have hk : x.2 = y.2 := by omega
  exact Prod.ext hq hk

lemma poolBits_subset_structuredPool (Q A : ℕ) (hlog : A = Nat.log 2 Q) (c : ℕ → ℕ) :
    poolBits Q A c ⊆ structuredPool Q := by
  intro d hd
  rw [poolBits] at hd
  rcases Finset.mem_image.mp hd with ⟨qk, hqk, rfl⟩
  rw [Finset.mem_filter, Finset.mem_product] at hqk
  rcases hqk with ⟨⟨hqmem, hk⟩, hbit⟩
  have hkA : qk.2 ≤ A := by
    have := Finset.mem_range.mp hk
    omega
  have hexp : A - qk.2 ∈ Finset.range (Nat.log 2 Q + 1) := by
    rw [Finset.mem_range]
    omega
  rw [structuredPool, Finset.mem_union]
  rcases Finset.mem_insert.mp hqmem with hq1 | hqprime
  · left
    rw [Finset.mem_image]
    refine ⟨A - qk.2, hexp, ?_⟩
    simp [hq1]
  · right
    rw [Finset.mem_biUnion]
    refine ⟨qk.1, hqprime, ?_⟩
    rw [Finset.mem_image]
    exact ⟨A - qk.2, hexp, rfl⟩

lemma sum_poolBits (Q A : ℕ) (c : ℕ → ℕ) {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ d ∈ poolBits Q A c, f d) =
      ∑ q ∈ insert 1 (oddPrimes (2 * Q - 1)), ∑ k ∈ Finset.range (A + 1),
        if (c q / 2 ^ k) % 2 = 1 then f (q * 2 ^ (A - k)) else 0 := by
  classical
  unfold poolBits
  rw [Finset.sum_image]
  · rw [Finset.sum_filter, Finset.sum_product]
  · intro x hx y hy hxy
    have hxS : x ∈ (insert 1 (oddPrimes (2 * Q - 1)) ×ˢ Finset.range (A + 1)) :=
      (Finset.mem_filter.mp hx).1
    have hyS : y ∈ (insert 1 (oddPrimes (2 * Q - 1)) ×ˢ Finset.range (A + 1)) :=
      (Finset.mem_filter.mp hy).1
    exact poolBits_map_injOn Q A hxS hyS hxy


lemma exists_nat_rep_Icc_zmod (p lo hi : ℕ) [NeZero p] (hp : 0 < p)
    (hlo : lo ≤ hi) (hlen : p ≤ hi - lo + 1) (z : ZMod p) :
    ∃ T : ℕ, lo ≤ T ∧ T ≤ hi ∧ T < lo + p ∧ (T : ZMod p) = z := by
  classical
  let t := z.val
  let r := (t + p - lo % p) % p
  let T := lo + r
  have htlt : t < p := ZMod.val_lt z
  have hrlt : r < p := Nat.mod_lt _ hp
  have hlo_lt : lo % p < p := Nat.mod_lt lo hp
  have hlo_le : lo % p ≤ t + p := by omega
  have hTmod : T % p = t := by
    dsimp [T, r]
    calc
      (lo + (t + p - lo % p) % p) % p
          = (lo + (t + p - lo % p)) % p :=
              Nat.add_mod_mod lo (t + p - lo % p) p
      _ = (lo % p + (t + p - lo % p)) % p :=
              (Nat.mod_add_mod lo p (t + p - lo % p)).symm
      _ = (t + p) % p := by
              have hcancel : lo % p + (t + p - lo % p) = t + p := by omega
              rw [hcancel]
      _ = t := by
              have htp : t + p = p * 1 + t := by omega
              rw [htp, Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
  have hTlo : lo ≤ T := by dsimp [T]; omega
  have hTlt : T < lo + p := by
    change lo + r < lo + p
    omega
  have hThi : T ≤ hi := by
    change lo + r ≤ hi
    have hrle : r ≤ p - 1 := by omega
    have hlp : lo + (p - 1) ≤ hi := by omega
    exact le_trans (Nat.add_le_add_left hrle lo) hlp
  have hcast : (T : ZMod p) = (t : ZMod p) := by
    refine (ZMod.natCast_eq_natCast_iff' T t p).mpr ?_
    rw [hTmod, Nat.mod_eq_of_lt htlt]
  refine ⟨T, hTlo, hThi, hTlt, ?_⟩
  calc (T : ZMod p) = (t : ZMod p) := hcast
    _ = z := by dsimp [t]; exact ZMod.natCast_zmod_val z

/-! ## Digit-interval coverage for `stageAfter` -/

/-- The digit-interval coverage predicate for stage `k`. -/
def StageCover (M k : ℕ) : Prop :=
  ∀ N, (stageAfter M k).A ≤ N → N ≤ (stageAfter M k).B →
    ∃ c : ℕ → ℕ,
      (∀ q ∈ oddPrimes (6 + k), c q ≤ M) ∧
      N = ∑ q ∈ oddPrimes (6 + k), c q * ((stageAfter M k).P / q)

lemma oddPrimes_succ_of_prime (k : ℕ) (hq : Nat.Prime (7 + k)) :
    oddPrimes (6 + (k + 1)) = insert (7 + k) (oddPrimes (6 + k)) := by
  ext x
  simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx3, hxle⟩, hxp⟩
    by_cases hxq : x = 7 + k
    · exact Or.inl hxq
    · exact Or.inr ⟨⟨hx3, by omega⟩, hxp⟩
  · rintro (rfl | ⟨⟨hx3, hxle⟩, hxp⟩)
    · exact ⟨⟨by omega, by omega⟩, hq⟩
    · exact ⟨⟨hx3, by omega⟩, hxp⟩

lemma oddPrimes_succ_of_not_prime (k : ℕ) (hq : ¬ Nat.Prime (7 + k)) :
    oddPrimes (6 + (k + 1)) = oddPrimes (6 + k) := by
  ext x
  simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hx3, hxle⟩, hxp⟩
    refine ⟨⟨hx3, ?_⟩, hxp⟩
    by_contra hlt
    have hxq : x = 7 + k := by omega
    subst hxq
    exact hq hxp
  · rintro ⟨⟨hx3, hxle⟩, hxp⟩
    exact ⟨⟨hx3, by omega⟩, hxp⟩

lemma oddPrimeProd_succ_of_prime (k : ℕ) (hq : Nat.Prime (7 + k)) :
    oddPrimeProd (6 + (k + 1)) = (7 + k) * oddPrimeProd (6 + k) := by
  unfold oddPrimeProd
  rw [oddPrimes_succ_of_prime k hq]
  have hnotmem : (7 + k) ∉ oddPrimes (6 + k) := by
    rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.prod_insert hnotmem]

lemma not_dvd_oddPrimeProd_of_lt_prime (q n : ℕ) (hq : Nat.Prime q) (hle : n < q) :
    ¬ q ∣ oddPrimeProd n := by
  intro hdvd
  unfold oddPrimeProd at hdvd
  rcases (Prime.dvd_finsetProd_iff hq.prime id).mp hdvd with ⟨p, hp, hqp⟩
  have hpprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hple : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hle' : q ≤ p := Nat.le_of_dvd hpprime.pos hqp
  omega

lemma baseStage_cover (M N : ℕ) (hM : 5 ≤ M) (hNlo : 15 ≤ N) (hNhi : N ≤ 5 * M) :
    ∃ c : ℕ → ℕ,
      (∀ q ∈ oddPrimes 6, c q ≤ M) ∧
      N = ∑ q ∈ oddPrimes 6, c q * ((baseStage M).P / q) := by
  have hb : 3 * (5 - 1) ≤ N := by omega
  rcases exists_mod_digit 5 3 N (by norm_num) (by norm_num) hb with
    ⟨b, hb_lt, a, hN_eq⟩
  have h5a : 5 * a ≤ N := by
    calc 5 * a ≤ 5 * a + 3 * b := Nat.le_add_right _ _
      _ = N := hN_eq.symm
  have haM : a ≤ M := by
    have h5aM : 5 * a ≤ 5 * M := le_trans h5a hNhi
    exact Nat.le_of_mul_le_mul_left h5aM (by omega)
  let c : ℕ → ℕ := fun q => if q = 3 then a else if q = 5 then b else 0
  have hset : oddPrimes 6 = {3, 5} := by decide
  refine ⟨c, ?_, ?_⟩
  · intro q hq
    rw [hset] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [c, haM]
    · simp [c]
      omega
  · rw [hset, hN_eq]
    simp [c, baseStage]
    ring

/-- One digit-recursion step: if `[A,B]` is covered at the old scale `P`, then
`[P(q-1)+qA, q(B+Tq P)]` is covered at scale `P q` by adjoining the new
digit `c_q ≤ M`, where `Tq = (M-(q-1))/q`. -/
lemma stepStage_cover (S : Finset ℕ) (M q P A B Tq : ℕ)
    (hq : Nat.Prime q) (hqS : q ∉ S) (hnotdiv : ¬ q ∣ P)
    (hP : 0 < P) (hAB : A ≤ B) (hL : P ≤ B - A + 1)
    (hdiv : ∀ p ∈ S, p ∣ P) (hMq : q ≤ M)
    (hTqdef : Tq = (M - (q - 1)) / q)
    (hScover : ∀ N, A ≤ N → N ≤ B →
      ∃ c : ℕ → ℕ,
        (∀ p ∈ S, c p ≤ M) ∧
        N = ∑ p ∈ S, c p * (P / p)) :
    ∀ N, P * (q - 1) + q * A ≤ N → N ≤ q * (B + Tq * P) →
      ∃ c : ℕ → ℕ,
        (∀ p ∈ insert q S, c p ≤ M) ∧
        N = ∑ p ∈ insert q S, c p * ((P * q) / p) := by
  intro N hNlo hNhi
  have hbaseN : P * (q - 1) ≤ N :=
    le_trans (Nat.le_add_right _ _) hNlo
  rcases exists_mod_digit q P N hq hnotdiv hbaseN with ⟨a, ha_lt, sN, hN_eq⟩
  have ha_le : a ≤ q - 1 := by omega
  have hPa_le : P * a ≤ P * (q - 1) := Nat.mul_le_mul_left P ha_le
  have hAsN : A ≤ sN := by
    have hsum : q * A + P * a ≤ q * sN + P * a := by
      calc q * A + P * a = P * a + q * A := Nat.add_comm _ _
        _ ≤ P * (q - 1) + q * A := Nat.add_le_add_right hPa_le _
        _ ≤ N := hNlo
        _ = q * sN + P * a := hN_eq
    have hqs : q * A ≤ q * sN := Nat.le_of_add_le_add_right hsum
    exact Nat.le_of_mul_le_mul_left hqs hq.pos
  have hsNle : sN ≤ B + Tq * P := by
    have hqs_le : q * sN ≤ q * (B + Tq * P) := by
      calc q * sN ≤ q * sN + P * a := Nat.le_add_right _ _
        _ = N := hN_eq.symm
        _ ≤ q * (B + Tq * P) := hNhi
    exact Nat.le_of_mul_le_mul_left hqs_le hq.pos
  obtain ⟨t, htTq, hAold, hBold, hsNdecomp⟩ :=
    exists_top_digit A B P Tq sN hP hAB hL hAsN hsNle
  let Nold : ℕ := sN - P * t
  have hNold_lo : A ≤ Nold := by simpa [Nold] using hAold
  have hNold_hi : Nold ≤ B := by simpa [Nold] using hBold
  have hsN_eq : sN = Nold + P * t := by simpa [Nold] using hsNdecomp
  obtain ⟨c, hcbound, hcsum⟩ := hScover Nold hNold_lo hNold_hi
  let d : ℕ := a + q * t
  have hdM : d ≤ M := by
    have hdivq : ((M - (q - 1)) / q) * q ≤ M - (q - 1) :=
      Nat.div_mul_le_self _ _
    have hqT : q * t ≤ q * Tq := Nat.mul_le_mul_left q htTq
    have hTqeq : q * Tq = ((M - (q - 1)) / q) * q := by rw [hTqdef]; ring
    calc d = a + q * t := rfl
      _ ≤ (q - 1) + q * Tq := Nat.add_le_add ha_le hqT
      _ = (q - 1) + ((M - (q - 1)) / q) * q := by rw [hTqeq]
      _ ≤ (q - 1) + (M - (q - 1)) := Nat.add_le_add_left hdivq _
      _ = M := by omega
  refine ⟨fun p => if p = q then d else c p, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · simp [d]
      exact hdM
    · have hpq : p ≠ q := fun h => hqS (h ▸ hpS)
      simp [hpq]
      exact hcbound p hpS
  · rw [Finset.sum_insert hqS]
    dsimp only
    rw [if_pos rfl]
    have hsum_old : (∑ p ∈ S, (if p = q then d else c p) * ((P * q) / p))
        = ∑ p ∈ S, c p * (q * (P / p)) := by
      apply Finset.sum_congr rfl
      intro p hpS
      have hpq : p ≠ q := fun h => hqS (h ▸ hpS)
      rw [if_neg hpq]
      have hpdiv := hdiv p hpS
      congr 1
      calc (P * q) / p = (q * P) / p := by rw [Nat.mul_comm P q]
        _ = q * (P / p) := Nat.mul_div_assoc q hpdiv
    rw [hsum_old]
    have hPqdiv : (P * q) / q = P := Nat.mul_div_cancel P hq.pos
    rw [hPqdiv]
    have hsum_ring : (∑ p ∈ S, c p * (q * (P / p)))
        = q * (∑ p ∈ S, c p * (P / p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [hsum_ring, ← hcsum]
    symm
    have hd_eq : d = a + q * t := rfl
    calc d * P + q * Nold = P * a + P * (q * t) + q * Nold := by rw [hd_eq]; ring
      _ = P * a + q * (Nold + P * t) := by ring
      _ = P * a + q * sN := by rw [← hsN_eq]
      _ = q * sN + P * a := Nat.add_comm _ _
      _ = N := hN_eq.symm

/-- Digit-interval coverage for every stage `stageAfter M k` under the
`UI(Q)` hypotheses, stated with `stageAfter`'s product. -/
lemma stageAfter_cover_aux (Q A k : ℕ) (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q) :
    ∀ (hk : 6 + k ≤ 2 * Q - 1), StageCover (2 * Q - 1) k := by
  let M : ℕ := 2 * Q - 1
  change ∀ (_ : 6 + k ≤ M), StageCover M k
  induction k with
  | zero =>
      intro _ N hNlo hNhi
      have hM5 : 5 ≤ M := by dsimp [M]; omega
      simp only [stageAfter, baseStage] at hNlo hNhi
      obtain ⟨c, hcb, hceq⟩ := baseStage_cover M N hM5 hNlo hNhi
      refine ⟨c, ?_, ?_⟩
      · simpa [stageAfter] using hcb
      · simpa [stageAfter] using hceq
  | succ k ih =>
      intro hk N hNlo hNhi
      have hkold : 6 + k ≤ M := by omega
      by_cases hqprime : Nat.Prime (7 + k)
      · set q : ℕ := 7 + k with hqdef
        set P : ℕ := (stageAfter M k).P with hPdef
        set A0 : ℕ := (stageAfter M k).A with hAdef
        set B0 : ℕ := (stageAfter M k).B with hBdef
        set Tq : ℕ := (M - (q - 1)) / q with hTqdef
        have hqprime' : Nat.Prime q := by simpa [q] using hqprime
        have hAnew : (stageAfter M (k + 1)).A = P * (q - 1) + q * A0 := by
          simp [stageAfter, hqprime, stepStage, P, A0, q]
        have hBnew : (stageAfter M (k + 1)).B = q * (B0 + Tq * P) := by
          simp [stageAfter, hqprime, stepStage, B0, P, Tq, q]
        have hPnew : (stageAfter M (k + 1)).P = P * q := by
          simp [stageAfter, hqprime, stepStage, P, q]
        have hPold : P = oddPrimeProd (6 + k) := by
          simpa [P] using stageAfter_P_eq_oddPrimeProd M k
        have hnotdiv : ¬ q ∣ P := by
          rw [hPold]
          exact not_dvd_oddPrimeProd_of_lt_prime q (6 + k) hqprime' (by dsimp [q]; omega)
        have hPpos : 0 < P := by
          rw [hPold]
          exact oddPrimeProd_pos (6 + k)
        have hAB : A0 ≤ B0 := by
          have hinv := stageAfter_len_invariant Q A k hQpow hQ8 (by omega)
          simpa [M, A0, B0] using hinv.1
        have hL : P ≤ B0 - A0 + 1 := by
          have hlen := stageAfter_len_ge_P Q A k hQpow hQ8 (by omega)
          simpa [M, P, A0, B0] using hlen
        have hdiv : ∀ p ∈ oddPrimes (6 + k), p ∣ P := by
          intro p hp
          rw [hPold]
          unfold oddPrimeProd
          exact Finset.dvd_prod_of_mem id hp
        have hqS : q ∉ oddPrimes (6 + k) := by
          rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
          dsimp [q]
          omega
        have hMq : q ≤ M := by
          dsimp [q, M]
          omega
        have hScover : ∀ N, A0 ≤ N → N ≤ B0 →
            ∃ c : ℕ → ℕ,
              (∀ p ∈ oddPrimes (6 + k), c p ≤ M) ∧
              N = ∑ p ∈ oddPrimes (6 + k), c p * (P / p) := by
          simpa [StageCover, P, A0, B0] using ih hkold
        rw [hAnew] at hNlo
        rw [hBnew] at hNhi
        have hstep := stepStage_cover (oddPrimes (6 + k)) M q P A0 B0 Tq
          hqprime' hqS hnotdiv hPpos hAB hL hdiv hMq hTqdef hScover N hNlo hNhi
        obtain ⟨c, hcb, hceq⟩ := hstep
        have hpset : oddPrimes (6 + (k + 1)) = insert q (oddPrimes (6 + k)) := by
          simpa [q] using oddPrimes_succ_of_prime k hqprime
        refine ⟨c, ?_, ?_⟩
        · intro p hp
          rw [hpset] at hp
          exact hcb p hp
        · rw [hpset, hPnew]
          exact hceq
      · have hseq : stageAfter M (k + 1) = stageAfter M k := by
          simp [stageAfter, hqprime]
        have hpset : oddPrimes (6 + (k + 1)) = oddPrimes (6 + k) :=
          oddPrimes_succ_of_not_prime k hqprime
        have hNlo' : (stageAfter M k).A ≤ N := by simpa [hseq] using hNlo
        have hNhi' : N ≤ (stageAfter M k).B := by simpa [hseq] using hNhi
        have h := ih hkold N hNlo' hNhi'
        rw [hseq, hpset]
        exact h

/-- Exact `stageAfter_cover` theorem requested for `UniformInterval`: under the
`UI(Q)` hypotheses `Q = 2^A`, `8 ≤ Q`, `6 + k ≤ 2Q - 1`, every integer `N` in
the stage interval `[s.A, s.B]` has bounded digits over the odd primes `≤ 6+k`
with weights `oddPrimeProd (6+k) / q`. -/
theorem stageAfter_cover (Q A k N : ℕ) (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hk : 6 + k ≤ 2 * Q - 1)
    (hNlo : (stageAfter (2 * Q - 1) k).A ≤ N)
    (hNhi : N ≤ (stageAfter (2 * Q - 1) k).B) :
    ∃ c : ℕ → ℕ,
      (∀ q ∈ oddPrimes (6 + k), c q ≤ 2 * Q - 1) ∧
      N = ∑ q ∈ oddPrimes (6 + k), c q * (oddPrimeProd (6 + k) / q) := by
  have h := stageAfter_cover_aux Q A k hQpow hQ8 hk N hNlo hNhi
  rcases h with ⟨c, hcb, hceq⟩
  refine ⟨c, hcb, ?_⟩
  have hP := stageAfter_P_eq_oddPrimeProd (2 * Q - 1) k
  simpa [StageCover, hP] using hceq

end Erdos311LocalPool

open scoped BigOperators

namespace Erdos311PoolSum

/-- The odd primes `3 ≤ q ≤ M`. -/
def oddPrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter Nat.Prime

/-- Product of the odd primes at most `M`. -/
def oddPrimeProd (M : ℕ) : ℕ :=
  ∏ q ∈ oddPrimes M, q

/-- The structured pool: `2^b` and `q * 2^b` with `q` an odd prime at most
`2Q-1` and `b ≤ log₂ Q`. -/
noncomputable def structuredPool (Q : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 Q + 1)).image (fun b => 2 ^ b)) ∪
    ((oddPrimes (2 * Q - 1)).biUnion fun q =>
      (Finset.range (Nat.log 2 Q + 1)).image (fun b => q * 2 ^ b))

/-- The bit-image set of the digit vector `c` and top digit `a0` at stage `Q = 2^A`. -/
noncomputable def poolBits (Q A : ℕ) (c : ℕ → ℕ) (a0 : ℕ) : Finset ℕ :=
  (((Finset.range (A + 1)).filter (fun k => (a0 / 2 ^ k) % 2 = 1)).image
      (fun k => 2 ^ (A - k))) ∪
    ((oddPrimes (2 * Q - 1)).biUnion fun q =>
      ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
        (fun k => q * 2 ^ (A - k)))

/-! ## Basic facts about the odd-prime product -/

lemma mem_oddPrimes {M q : ℕ} :
    q ∈ oddPrimes M ↔ 3 ≤ q ∧ q ≤ M ∧ q.Prime := by
  simp [oddPrimes, and_assoc]

lemma prime_of_mem_oddPrimes {M q : ℕ} (hq : q ∈ oddPrimes M) : q.Prime :=
  (mem_oddPrimes.mp hq).2.2

lemma three_le_of_mem_oddPrimes {M q : ℕ} (hq : q ∈ oddPrimes M) : 3 ≤ q :=
  (mem_oddPrimes.mp hq).1

lemma le_of_mem_oddPrimes {M q : ℕ} (hq : q ∈ oddPrimes M) : q ≤ M :=
  (mem_oddPrimes.mp hq).2.1

lemma oddPrimeProd_pos (M : ℕ) : 0 < oddPrimeProd M := by
  unfold oddPrimeProd
  exact Finset.prod_pos (fun q hq => by
    have := three_le_of_mem_oddPrimes hq
    omega)

/-! ## Uniqueness and disjointness of `q * 2^b` representations -/

lemma oddPrime_dvd_two_pow_imp_eq_two {q a : ℕ} (hq : q.Prime)
    (h : q ∣ 2 ^ a) : q = 2 := by
  have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
  have hq2' : 2 ≤ q := hq.two_le
  omega

lemma pow_two_ne_oddPrime_mul_pow_two {q a b : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    (2 : ℕ) ^ a ≠ q * 2 ^ b := by
  intro h
  have hdvd : q ∣ 2 ^ a := by
    rw [h]
    exact dvd_mul_right q (2 ^ b)
  have hq2 := oddPrime_dvd_two_pow_imp_eq_two hq hdvd
  omega

lemma oddPrime_mul_pow_two_ne_of_ne {q1 q2 b1 b2 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime)
    (h13 : 3 ≤ q1) (h23 : 3 ≤ q2) (hne : q1 ≠ q2) :
    q1 * 2 ^ b1 ≠ q2 * 2 ^ b2 := by
  intro h
  have hdvd : q1 ∣ q2 * 2 ^ b2 := ⟨2 ^ b1, h.symm⟩
  rcases (hq1.dvd_mul).mp hdvd with h12 | h1p
  · have heq : q1 = q2 := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h12
    exact hne heq
  · have heq : q1 = 2 := oddPrime_dvd_two_pow_imp_eq_two hq1 h1p
    omega

lemma disjoint_pow_image_biUnion (Q A : ℕ) (c : ℕ → ℕ) (a0 : ℕ) :
    Disjoint
      (((Finset.range (A + 1)).filter (fun k => (a0 / 2 ^ k) % 2 = 1)).image
        (fun k => 2 ^ (A - k)))
      ((oddPrimes (2 * Q - 1)).biUnion fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
  rw [Finset.disjoint_left]
  intro x hx0 hxq
  rw [Finset.mem_image] at hx0
  rcases hx0 with ⟨k0, _hk0, hx0eq⟩
  rw [Finset.mem_biUnion] at hxq
  rcases hxq with ⟨q, hqC, hxqmem⟩
  rw [Finset.mem_image] at hxqmem
  rcases hxqmem with ⟨kq, _hkq, hxqeq⟩
  have hqprime := prime_of_mem_oddPrimes hqC
  have hq3 := three_le_of_mem_oddPrimes hqC
  have heq : (2 : ℕ) ^ (A - k0) = q * 2 ^ (A - kq) := by
    calc
      (2 : ℕ) ^ (A - k0) = x := hx0eq
      _ = q * 2 ^ (A - kq) := hxqeq.symm
  exact pow_two_ne_oddPrime_mul_pow_two hqprime hq3 heq

lemma pairwiseDisjoint_prime_image_biUnion (Q A : ℕ) (c : ℕ → ℕ) :
    ((oddPrimes (2 * Q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
  intro q1 hq1 q2 hq2 hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨k1, _hk1, hx1eq⟩
  rcases hx2 with ⟨k2, _hk2, hx2eq⟩
  have heq : q1 * 2 ^ (A - k1) = q2 * 2 ^ (A - k2) := by
    calc
      q1 * 2 ^ (A - k1) = x := hx1eq
      _ = q2 * 2 ^ (A - k2) := hx2eq.symm
  exact oddPrime_mul_pow_two_ne_of_ne
    (prime_of_mem_oddPrimes hq1) (prime_of_mem_oddPrimes hq2)
    (three_le_of_mem_oddPrimes hq1) (three_le_of_mem_oddPrimes hq2) hne heq

/-! ## Binary digit sum -/

lemma sum_bits_eq (A c : ℕ) (hc : c < 2 ^ (A + 1)) :
    (∑ k ∈ Finset.range (A + 1), ((c / 2 ^ k) % 2) * 2 ^ k) = c := by
  induction A generalizing c with
  | zero =>
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with rfl | rfl <;> norm_num
  | succ A ih =>
      rw [Finset.sum_range_succ']
      have h0 : ((c / 2 ^ 0) % 2) * 2 ^ 0 = c % 2 := by norm_num
      rw [h0]
      have hshift : ∀ k ∈ Finset.range (A + 1),
          ((c / 2 ^ (k + 1)) % 2) * 2 ^ (k + 1) =
            2 * (((c / 2) / 2 ^ k) % 2 * 2 ^ k) := by
        intro k hk
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [pow_succ]
          ring
        rw [hpow]
        have hdiv : c / (2 * 2 ^ k) = (c / 2) / 2 ^ k := by
          rw [Nat.div_div_eq_div_mul]
        rw [hdiv]
        ring
      rw [Finset.sum_congr rfl hshift]
      rw [← Finset.mul_sum]
      have hcdiv : c / 2 < 2 ^ (A + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        have hpow : 2 ^ (A + 1) * 2 = 2 ^ (A + 1 + 1) :=
          (pow_succ 2 (A + 1)).symm
        rw [hpow]
        simpa [Nat.add_assoc] using hc
      rw [ih (c / 2) hcdiv]
      have hcd : c % 2 + 2 * (c / 2) = c := Nat.mod_add_div c 2
      omega

lemma sum_filter_bit {α : Type*} [Semiring α] (A m : ℕ) (f : ℕ → α) :
    (∑ k ∈ (Finset.range (A + 1)).filter (fun k => (m / 2 ^ k) % 2 = 1), f k)
      = ∑ k ∈ Finset.range (A + 1), (((m / 2 ^ k) % 2 : ℕ) : α) * f k := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  have hmod : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by
    have := Nat.mod_lt (m / 2 ^ k) (by norm_num : 0 < 2)
    omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ## Subset of the structured pool -/

lemma log_two_pow_eq (A : ℕ) : Nat.log 2 (2 ^ A) = A :=
  Nat.log_pow (b := 2) (by norm_num) A

theorem poolBits_subset_structuredPool
    (Q A : ℕ) (c : ℕ → ℕ) (a0 : ℕ)
    (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q) :
    poolBits Q A c a0 ⊆ structuredPool Q := by
  intro d hd
  have hlog : Nat.log 2 Q = A := by
    rw [hQpow, log_two_pow_eq]
  rw [poolBits] at hd
  rcases Finset.mem_union.mp hd with h0 | hq
  · rw [Finset.mem_image] at h0
    rcases h0 with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk
    have hkA : k ≤ A := by
      have := hk.1
      rw [Finset.mem_range] at this
      omega
    have hb : A - k ∈ Finset.range (Nat.log 2 Q + 1) := by
      rw [Finset.mem_range, hlog]
      omega
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    exact ⟨A - k, hb, rfl⟩
  · rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨q, hqC, hdq⟩
    rw [Finset.mem_image] at hdq
    rcases hdq with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk
    have hkA : k ≤ A := by
      have := hk.1
      rw [Finset.mem_range] at this
      omega
    have hb : A - k ∈ Finset.range (Nat.log 2 Q + 1) := by
      rw [Finset.mem_range, hlog]
      omega
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨q, hqC, ?_⟩
    rw [Finset.mem_image]
    exact ⟨A - k, hb, rfl⟩

/-! ## Real bit-sum helpers -/

lemma sum_bit_inv_two_real (A m : ℕ) (hm : m < 2 ^ (A + 1)) :
    (∑ k ∈ (Finset.range (A + 1)).filter (fun k => (m / 2 ^ k) % 2 = 1),
        (1 : ℝ) / ((2 ^ (A - k) : ℕ) : ℝ))
      = (m : ℝ) / ((2 ^ A : ℕ) : ℝ) := by
  rw [sum_filter_bit]
  have hterm : ∀ k ∈ Finset.range (A + 1),
      (((m / 2 ^ k) % 2 : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (A - k) : ℕ) : ℝ))
        = (((m / 2 ^ k) % 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) /
            ((2 ^ A : ℕ) : ℝ) := by
    intro k hk
    have hkA : k ≤ A := by
      rw [Finset.mem_range] at hk
      omega
    have hpowN : 2 ^ k * 2 ^ (A - k) = 2 ^ A := by
      rw [← pow_add]
      congr 1
      omega
    have hpowR : (((2 ^ k : ℕ)) : ℝ) * (((2 ^ (A - k) : ℕ)) : ℝ) =
        ((2 ^ A : ℕ) : ℝ) := by
      exact_mod_cast hpowN
    have haR : (((2 ^ (A - k) : ℕ)) : ℝ) ≠ 0 := by positivity
    have hcR : (((2 ^ A : ℕ)) : ℝ) ≠ 0 := by positivity
    have hinv : (1 : ℝ) / (((2 ^ (A - k) : ℕ)) : ℝ)
        = (((2 ^ k : ℕ)) : ℝ) / ((2 ^ A : ℕ) : ℝ) := by
      rw [div_eq_div_iff haR hcR]
      rw [one_mul]
      exact hpowR.symm
    rw [hinv]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hcast : (∑ k ∈ Finset.range (A + 1),
      (((m / 2 ^ k) % 2 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ))
      = ((∑ k ∈ Finset.range (A + 1), ((m / 2 ^ k) % 2) * 2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [Nat.cast_mul]
  rw [hcast, sum_bits_eq A m hm]

lemma sum_bit_inv_prime_mul_real (A q m : ℕ) (hq : 0 < q) (hm : m < 2 ^ (A + 1)) :
    (∑ d ∈ ((Finset.range (A + 1)).filter
        (fun k => (m / 2 ^ k) % 2 = 1)).image (fun k => q * 2 ^ (A - k)),
        (1 : ℝ) / (d : ℝ))
      = (m : ℝ) / ((q : ℝ) * ((2 ^ A : ℕ) : ℝ)) := by
  classical
  set s := (Finset.range (A + 1)).filter (fun k => (m / 2 ^ k) % 2 = 1) with hs
  rw [Finset.sum_image]
  · have hterm : ∀ k ∈ s,
        ((1 : ℝ) / (((q * 2 ^ (A - k) : ℕ)) : ℝ))
          = (1 / (q : ℝ)) * ((1 : ℝ) / (((2 ^ (A - k) : ℕ)) : ℝ)) := by
      intro k _hk
      rw [Nat.cast_mul, one_div_mul_one_div]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.mul_sum]
    rw [hs]
    rw [sum_bit_inv_two_real A m hm]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hDR : (((2 ^ A : ℕ)) : ℝ) ≠ 0 := by positivity
    field_simp [hqR, hDR]
  · intro x hx y hy hxy
    have hxle : x ≤ A := by
      have hxmem : x ∈ s := Finset.mem_coe.mp hx
      rw [hs, Finset.mem_filter, Finset.mem_range] at hxmem
      omega
    have hyle : y ≤ A := by
      have hymem : y ∈ s := Finset.mem_coe.mp hy
      rw [hs, Finset.mem_filter, Finset.mem_range] at hymem
      omega
    have hpow : 2 ^ (A - x) = 2 ^ (A - y) := Nat.mul_left_cancel hq hxy
    have hAx : A - x = A - y :=
      Nat.pow_right_injective (show 2 ≤ 2 by norm_num) hpow
    omega

/-! ## Real cost identity -/

theorem sum_poolBits_inv_real
    (Q A : ℕ) (c : ℕ → ℕ) (a0 : ℕ)
    (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hc : ∀ q ∈ oddPrimes (2 * Q - 1), c q < 2 ^ (A + 1))
    (ha0 : a0 < 2 ^ (A + 1)) :
    (∑ d ∈ poolBits Q A c a0, (1 : ℝ) / (d : ℝ)) =
      ((a0 * oddPrimeProd (2 * Q - 1) +
        ∑ q ∈ oddPrimes (2 * Q - 1), c q * (oddPrimeProd (2 * Q - 1) / q) : ℕ) : ℝ) /
        ((Q : ℝ) * (oddPrimeProd (2 * Q - 1) : ℝ)) := by
  classical
  rw [poolBits]
  set C : Finset ℕ := oddPrimes (2 * Q - 1) with hC
  set P : ℕ := oddPrimeProd (2 * Q - 1) with hP
  have hPdef : P = ∏ q ∈ C, q := by
    rw [hP]
    unfold oddPrimeProd
    rw [← hC]
  have hPpos : 0 < P := oddPrimeProd_pos (2 * Q - 1)
  have hdist0 : Disjoint
      (((Finset.range (A + 1)).filter (fun k => (a0 / 2 ^ k) % 2 = 1)).image
        (fun k => 2 ^ (A - k)))
      (C.biUnion fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
    rw [hC]
    exact disjoint_pow_image_biUnion Q A c a0
  have hpair : (C : Set ℕ).PairwiseDisjoint
      (fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
    rw [hC]
    exact pairwiseDisjoint_prime_image_biUnion Q A c
  rw [Finset.sum_union hdist0]
  rw [Finset.sum_biUnion hpair]
  have hS0 : (∑ d ∈ (((Finset.range (A + 1)).filter
        (fun k => (a0 / 2 ^ k) % 2 = 1)).image (fun k : ℕ => (2 ^ (A - k) : ℕ))),
        (1 : ℝ) / (d : ℝ)) = (a0 : ℝ) / ((2 ^ A : ℕ) : ℝ) := by
    have := sum_bit_inv_prime_mul_real A 1 a0 (by norm_num) ha0
    simpa using this
  have hSq : ∀ q ∈ C,
      (∑ d ∈ ((Finset.range (A + 1)).filter
          (fun k => (c q / 2 ^ k) % 2 = 1)).image (fun k => q * 2 ^ (A - k)),
          (1 : ℝ) / (d : ℝ))
        = (c q : ℝ) / ((q : ℝ) * ((2 ^ A : ℕ) : ℝ)) := by
    intro q hq
    have hq' : q ∈ oddPrimes (2 * Q - 1) := by
      rw [← hC]
      exact hq
    have hqpos : 0 < q := by
      have := three_le_of_mem_oddPrimes hq'
      omega
    exact sum_bit_inv_prime_mul_real A q (c q) hqpos (hc q hq')
  rw [hS0]
  rw [Finset.sum_congr rfl hSq]
  rw [hQpow]
  have hDpos : (0 : ℝ) < ((2 ^ A : ℕ) : ℝ) := by positivity
  have hDne : ((2 ^ A : ℕ) : ℝ) ≠ 0 := ne_of_gt hDpos
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hPne : (P : ℝ) ≠ 0 := ne_of_gt hPposR
  have hTcast : ((a0 * P + ∑ q ∈ C, c q * (P / q) : ℕ) : ℝ)
      = (a0 : ℝ) * (P : ℝ) + ∑ q ∈ C, (c q : ℝ) * ((P / q : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q _hq
    rw [Nat.cast_mul]
  have ha0term : ((a0 : ℝ) * (P : ℝ)) / (((2 ^ A : ℕ) : ℝ) * (P : ℝ))
      = (a0 : ℝ) / ((2 ^ A : ℕ) : ℝ) := by
    field_simp [hDne, hPne]
  have hterm : ∀ q ∈ C,
      ((c q : ℝ) * ((P / q : ℕ) : ℝ)) / (((2 ^ A : ℕ) : ℝ) * (P : ℝ))
        = (c q : ℝ) / ((q : ℝ) * ((2 ^ A : ℕ) : ℝ)) := by
    intro q hq
    have hq' : q ∈ oddPrimes (2 * Q - 1) := by
      rw [← hC]
      exact hq
    have hqpos : 0 < q := by
      have := three_le_of_mem_oddPrimes hq'
      omega
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hqdivP : q ∣ P := by
      rw [hPdef]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    have hqleP : q ≤ P := Nat.le_of_dvd hPpos hqdivP
    have hPqpos : 0 < P / q := Nat.div_pos hqleP hqpos
    have hPqposR : (0 : ℝ) < ((P / q : ℕ) : ℝ) := by exact_mod_cast hPqpos
    have hPqne : ((P / q : ℕ) : ℝ) ≠ 0 := ne_of_gt hPqposR
    have hPqN : q * (P / q) = P := Nat.mul_div_cancel' hqdivP
    have hPqcast : ((P / q : ℕ) : ℝ) * (q : ℝ) = (P : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hPqN
      push_cast at this
      rwa [mul_comm] at this
    rw [← hPqcast]
    field_simp [hDne, hqR, hPqne]
  rw [hTcast, add_div, Finset.sum_div]
  rw [ha0term]
  rw [Finset.sum_congr rfl hterm]

/-! ## Modular bit-sum helpers -/

lemma sum_bit_mul_two_pow_zmod (p A m : ℕ) [Fact p.Prime]
    (hm : m < 2 ^ (A + 1)) :
    (∑ k ∈ Finset.range (A + 1),
        (((m / 2 ^ k) % 2 : ℕ) : ZMod p) * (((2 ^ k : ℕ)) : ZMod p))
      = (m : ZMod p) := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (sum_bits_eq A m hm)
  simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h

lemma mul_sum_bit_inv_mul_pow_zmod
    (p : ℕ) [Fact p.Prime] (Q A q m : ℕ)
    (hQ : (Q : ZMod p) = (2 : ZMod p) ^ A)
    (h2 : (2 : ZMod p) ≠ 0) (hq : (q : ZMod p) ≠ 0) (hqpos : 0 < q)
    (hm : m < 2 ^ (A + 1)) :
    ((Q : ZMod p) * (q : ZMod p)) *
      (∑ d ∈ ((Finset.range (A + 1)).filter
          (fun k => (m / 2 ^ k) % 2 = 1)).image (fun k => q * 2 ^ (A - k)),
        (d : ZMod p)⁻¹)
      = (m : ZMod p) := by
  classical
  set s := (Finset.range (A + 1)).filter (fun k => (m / 2 ^ k) % 2 = 1) with hs
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    have hterm : ∀ k ∈ s,
        ((Q : ZMod p) * (q : ZMod p)) * ((q * 2 ^ (A - k) : ℕ) : ZMod p)⁻¹
          = (2 : ZMod p) ^ k := by
      intro k hk
      have hkA : k ≤ A := by
        have hkmem : k ∈ s := hk
        rw [hs, Finset.mem_filter, Finset.mem_range] at hkmem
        omega
      have hpowne : ((2 : ZMod p) ^ (A - k)) ≠ 0 := pow_ne_zero _ h2
      have hcastden : ((q * 2 ^ (A - k) : ℕ) : ZMod p)
          = (q : ZMod p) * (2 : ZMod p) ^ (A - k) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        norm_num
      rw [hcastden, mul_inv, hQ]
      have hpowA : (2 : ZMod p) ^ A
          = (2 : ZMod p) ^ k * (2 : ZMod p) ^ (A - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpowA]
      field_simp [hq, hpowne]
    rw [Finset.sum_congr rfl hterm]
    have hf : (∑ k ∈ s, (2 : ZMod p) ^ k)
        = ∑ k ∈ Finset.range (A + 1),
            (((m / 2 ^ k) % 2 : ℕ) : ZMod p) * (((2 ^ k : ℕ)) : ZMod p) := by
      have hbit := sum_filter_bit (α := ZMod p) A m (fun k => (2 : ZMod p) ^ k)
      rw [hs]
      rw [hbit]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Nat.cast_pow]
      norm_num
    rw [hf]
    exact sum_bit_mul_two_pow_zmod p A m hm
  · intro x hx y hy hxy
    have hxle : x ≤ A := by
      have hxmem : x ∈ s := Finset.mem_coe.mp hx
      rw [hs, Finset.mem_filter, Finset.mem_range] at hxmem
      omega
    have hyle : y ≤ A := by
      have hymem : y ∈ s := Finset.mem_coe.mp hy
      rw [hs, Finset.mem_filter, Finset.mem_range] at hymem
      omega
    have hpow : 2 ^ (A - x) = 2 ^ (A - y) := Nat.mul_left_cancel hqpos hxy
    have hAx : A - x = A - y :=
      Nat.pow_right_injective (show 2 ≤ 2 by norm_num) hpow
    omega

/-! ## Modular cost identity -/

theorem sum_poolBits_inv_zmod
    (p : ℕ) (hp : p.Prime)
    (Q A : ℕ) (c : ℕ → ℕ) (a0 : ℕ)
    (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hc : ∀ q ∈ oddPrimes (2 * Q - 1), c q < 2 ^ (A + 1))
    (ha0 : a0 < 2 ^ (A + 1))
    (hpQ : Q * (2 * Q - 1) < p) :
    ((Q : ZMod p) * (oddPrimeProd (2 * Q - 1) : ZMod p)) *
      (∑ d ∈ poolBits Q A c a0, (d : ZMod p)⁻¹) =
      ((a0 * oddPrimeProd (2 * Q - 1) +
        ∑ q ∈ oddPrimes (2 * Q - 1), c q * (oddPrimeProd (2 * Q - 1) / q) : ℕ) : ZMod p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  rw [poolBits]
  set C : Finset ℕ := oddPrimes (2 * Q - 1) with hC
  set P : ℕ := oddPrimeProd (2 * Q - 1) with hP
  have hPdef : P = ∏ q ∈ C, q := by
    rw [hP]
    unfold oddPrimeProd
    rw [← hC]
  have hPpos : 0 < P := oddPrimeProd_pos (2 * Q - 1)
  have hQ1 : 1 ≤ Q := by omega
  have hMle : 2 * Q - 1 ≤ Q * (2 * Q - 1) := by
    calc
      2 * Q - 1 = 1 * (2 * Q - 1) := by rw [one_mul]
      _ ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right (2 * Q - 1) hQ1
  have hpgt2 : 2 < p := by
    have h15 : 15 ≤ 2 * Q - 1 := by omega
    have h120 : 8 * 15 ≤ Q * (2 * Q - 1) := Nat.mul_le_mul hQ8 h15
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hQcast : (Q : ZMod p) = (2 : ZMod p) ^ A := by
    rw [hQpow, Nat.cast_pow]
    norm_num
  have hdist0 : Disjoint
      (((Finset.range (A + 1)).filter (fun k => (a0 / 2 ^ k) % 2 = 1)).image
        (fun k : ℕ => (2 ^ (A - k) : ℕ)))
      (C.biUnion fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
    rw [hC]
    exact disjoint_pow_image_biUnion Q A c a0
  have hpair : (C : Set ℕ).PairwiseDisjoint
      (fun q =>
        ((Finset.range (A + 1)).filter (fun k => (c q / 2 ^ k) % 2 = 1)).image
          (fun k => q * 2 ^ (A - k))) := by
    rw [hC]
    exact pairwiseDisjoint_prime_image_biUnion Q A c
  rw [Finset.sum_union hdist0]
  rw [Finset.sum_biUnion hpair]
  have hS0 : (Q : ZMod p) *
      (∑ d ∈ (((Finset.range (A + 1)).filter
        (fun k => (a0 / 2 ^ k) % 2 = 1)).image (fun k : ℕ => (2 ^ (A - k) : ℕ))),
        (d : ZMod p)⁻¹) = (a0 : ZMod p) := by
    have h1ne : ((1 : ℕ) : ZMod p) ≠ 0 := by simp
    have h := mul_sum_bit_inv_mul_pow_zmod p Q A 1 a0 hQcast h2 h1ne (by norm_num) ha0
    simpa using h
  have hSqsum : ∀ q ∈ C,
      ((Q : ZMod p) * (q : ZMod p)) *
        (∑ d ∈ ((Finset.range (A + 1)).filter
          (fun k => (c q / 2 ^ k) % 2 = 1)).image (fun k => q * 2 ^ (A - k)),
          (d : ZMod p)⁻¹) = (c q : ZMod p) := by
    intro q hq
    have hq' : q ∈ oddPrimes (2 * Q - 1) := by
      rw [← hC]
      exact hq
    have hq3 := three_le_of_mem_oddPrimes hq'
    have hqpos : 0 < q := by omega
    have hqleM : q ≤ 2 * Q - 1 := le_of_mem_oddPrimes hq'
    have hq_lt_p : q < p := by
      have := hMle
      omega
    have hqmod : (q : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
      have hp_le_q : p ≤ q := Nat.le_of_dvd hqpos hdvd
      omega
    exact mul_sum_bit_inv_mul_pow_zmod p Q A q (c q) hQcast h2 hqmod hqpos (hc q hq')
  have hfirst : ((Q : ZMod p) * (P : ZMod p)) *
      (∑ d ∈ (((Finset.range (A + 1)).filter
        (fun k => (a0 / 2 ^ k) % 2 = 1)).image (fun k : ℕ => (2 ^ (A - k) : ℕ))),
        (d : ZMod p)⁻¹) = (a0 : ZMod p) * (P : ZMod p) := by
    rw [mul_comm (Q : ZMod p) (P : ZMod p), mul_assoc, hS0, mul_comm]
  rw [mul_add, hfirst, Finset.mul_sum]
  have hqterm : ∀ q ∈ C,
      ((Q : ZMod p) * (P : ZMod p)) *
        (∑ d ∈ ((Finset.range (A + 1)).filter
          (fun k => (c q / 2 ^ k) % 2 = 1)).image (fun k => q * 2 ^ (A - k)),
          (d : ZMod p)⁻¹) = ((c q * (P / q) : ℕ) : ZMod p) := by
    intro q hq
    have hqdivP : q ∣ P := by
      rw [hPdef]
      exact Finset.dvd_prod_of_mem (fun x => x) hq
    have hPqN : q * (P / q) = P := Nat.mul_div_cancel' hqdivP
    have hPqcast : (P : ZMod p) = (q : ZMod p) * ((P / q : ℕ) : ZMod p) := by
      calc
        (P : ZMod p) = ((q * (P / q) : ℕ) : ZMod p) := by rw [hPqN]
        _ = (q : ZMod p) * ((P / q : ℕ) : ZMod p) := by rw [Nat.cast_mul]
    have hQqP : ((Q : ZMod p) * (P : ZMod p)) =
        ((P / q : ℕ) : ZMod p) * ((Q : ZMod p) * (q : ZMod p)) := by
      rw [hPqcast]
      ring
    rw [hQqP, mul_assoc, hSqsum q hq, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hqterm]
  have hTcast : ((a0 * P + ∑ q ∈ C, c q * (P / q) : ℕ) : ZMod p)
      = (a0 : ZMod p) * (P : ZMod p) +
        ∑ q ∈ C, ((c q * (P / q) : ℕ) : ZMod p) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  rw [hTcast]

/-! ## Unified version matching the LocalPoolProof digit indexing -/

noncomputable def poolBitsUnified (Q A : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (((insert 1 (oddPrimes (2 * Q - 1))) ×ˢ Finset.range (A + 1)).filter
    (fun qk : ℕ × ℕ => (c qk.1 / 2 ^ qk.2) % 2 = 1)).image
    (fun qk => qk.1 * 2 ^ (A - qk.2))

lemma poolBitsUnified_eq (Q A : ℕ) (c : ℕ → ℕ) :
    poolBitsUnified Q A c = poolBits Q A c (c 1) := by
  ext d
  constructor
  · intro hd
    rw [poolBitsUnified, Finset.mem_image] at hd
    rcases hd with ⟨⟨q, k⟩, hx, hd⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    rcases hx with ⟨⟨hqmem, hkprop⟩, hbit⟩
    dsimp only at hqmem hkprop hbit hd
    rcases Finset.mem_insert.mp hqmem with hq | hqC
    · subst q
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨k, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by simpa using hkprop, by simpa using hbit⟩
      · simpa using hd
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨q, hqC, ?_⟩
      rw [Finset.mem_image]
      exact ⟨k, by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hkprop, hbit⟩, hd⟩
  · intro hd
    rw [poolBits] at hd
    rcases Finset.mem_union.mp hd with h0 | hq
    · rw [Finset.mem_image] at h0
      rcases h0 with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [poolBitsUnified, Finset.mem_image]
      refine ⟨(1, k), ?_, by simp⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Finset.mem_insert.mpr (Or.inl rfl), hk.1⟩, hk.2⟩
    · rw [Finset.mem_biUnion] at hq
      rcases hq with ⟨q, hqC, hdq⟩
      rw [Finset.mem_image] at hdq
      rcases hdq with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [poolBitsUnified, Finset.mem_image]
      refine ⟨(q, k), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Finset.mem_insert.mpr (Or.inr hqC), hk.1⟩, hk.2⟩

theorem sum_poolBitsUnified_inv_real
    (Q A : ℕ) (c : ℕ → ℕ)
    (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hc : ∀ q ∈ insert 1 (oddPrimes (2 * Q - 1)), c q < 2 ^ (A + 1)) :
    (∑ d ∈ poolBitsUnified Q A c, (1 : ℝ) / (d : ℝ)) =
      ((c 1 * oddPrimeProd (2 * Q - 1) +
        ∑ q ∈ oddPrimes (2 * Q - 1), c q * (oddPrimeProd (2 * Q - 1) / q) : ℕ) : ℝ) /
        ((Q * oddPrimeProd (2 * Q - 1) : ℕ) : ℝ) := by
  rw [poolBitsUnified_eq, Nat.cast_mul]
  exact sum_poolBits_inv_real Q A c (c 1) hQpow hQ8
    (fun q hq => hc q (Finset.mem_insert.mpr (Or.inr hq)))
    (hc 1 (Finset.mem_insert.mpr (Or.inl rfl)))

theorem sum_poolBitsUnified_inv_zmod
    (p : ℕ) (hp : p.Prime)
    (Q A : ℕ) (c : ℕ → ℕ)
    (hQpow : Q = 2 ^ A) (hQ8 : 8 ≤ Q)
    (hc : ∀ q ∈ insert 1 (oddPrimes (2 * Q - 1)), c q < 2 ^ (A + 1))
    (hpQ : Q * (2 * Q - 1) < p) :
    (((Q * oddPrimeProd (2 * Q - 1) : ℕ)) : ZMod p) *
      (∑ d ∈ poolBitsUnified Q A c, (d : ZMod p)⁻¹) =
      ((c 1 * oddPrimeProd (2 * Q - 1) +
        ∑ q ∈ oddPrimes (2 * Q - 1), c q * (oddPrimeProd (2 * Q - 1) / q) : ℕ) : ZMod p) := by
  rw [poolBitsUnified_eq, Nat.cast_mul]
  exact sum_poolBits_inv_zmod p hp Q A c (c 1) hQpow hQ8
    (fun q hq => hc q (Finset.mem_insert.mpr (Or.inr hq)))
    (hc 1 (Finset.mem_insert.mpr (Or.inl rfl))) hpQ

end Erdos311PoolSum

namespace Erdos311LocalPool

lemma stageAfter_count_eq_oddPrimeCount (M k : ℕ) :
    (stageAfter M k).count = oddPrimeCount (6 + k) := by
  have hpc := stageAfter_P_count M k
  unfold oddPrimeCount
  rw [oddPrimes_base_union k]
  have hdisj : Disjoint ({3, 5} : Finset ℕ) ((Finset.Icc 7 (6 + k)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rw [Finset.mem_filter, Finset.mem_Icc] at hx2
    rcases hx1 with rfl | rfl <;> omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hcard : ({3, 5} : Finset ℕ).card = 2 := by decide
  rw [hcard]
  have hcnt := hpc.2
  omega

theorem UniformInterval :
    ∀ Q : ℕ, 8 ≤ Q → Q = 2 ^ (Nat.log 2 Q) →
      let T := oddPrimeCount (2 * Q - 1)
      let P := oddPrimeProd (2 * Q - 1)
      let N0 := Q * P
      ∀ (p : ℕ) [NeZero p], p.Prime → Q * (2 * Q - 1) < p → 2 * N0 ≥ p →
        ∀ r : ZMod p, ∃ Dr : Finset ℕ,
          Dr ⊆ structuredPool Q ∧
          (∑ d ∈ Dr, (d : ZMod p)⁻¹) = r ∧
          (∑ d ∈ Dr, (1 : ℝ) / (d : ℝ)) ≤
            ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / (N0 : ℝ) := by
  intro Q hQ8 hQpow
  dsimp only
  intro p _inst hp hpdmax hp2N r
  haveI : Fact p.Prime := ⟨hp⟩
  let A : ℕ := Nat.log 2 Q
  let K : ℕ := 2 * Q - 7
  let P : ℕ := oddPrimeProd (2 * Q - 1)
  let T : ℕ := oddPrimeCount (2 * Q - 1)
  let N0 : ℕ := Q * P
  have hQpowA : Q = 2 ^ A := by simpa [A] using hQpow
  have hKle : 6 + K ≤ 2 * Q - 1 := by dsimp [K]; omega
  have hKeq : 6 + K = 2 * Q - 1 := by dsimp [K]; omega
  let s : Stage := stageAfter (2 * Q - 1) K
  have hsP : s.P = P := by
    dsimp [s, P]
    rw [stageAfter_P_eq_oddPrimeProd, hKeq]
  have hsCount : s.count = T := by
    dsimp [s, T]
    rw [stageAfter_count_eq_oddPrimeCount, hKeq]
  have hAB : s.A ≤ s.B := by
    have h := (stageAfter_len_invariant Q A K hQpowA hQ8 hKle).1
    simpa [s] using h
  have hlenP : P ≤ s.B - s.A + 1 := by
    have h := stageAfter_len_ge_P Q A K hQpowA hQ8 hKle
    simpa [s, hsP] using h
  have hAlo : s.A ≤ (T - 1) * P := by
    have h := stageAfter_A_bound (2 * Q - 1) K
    simpa [s, hsCount, hsP] using h
  have hPpos : 0 < P := by
    dsimp [P]
    exact oddPrimeProd_pos _
  have hlo_hi : s.A ≤ s.B + (2 * Q - 1) * P := by
    have hMpos : 0 ≤ (2 * Q - 1) * P := Nat.zero_le _
    omega
  have hlen : p ≤ (s.B + (2 * Q - 1) * P) - s.A + 1 := by
    have hsplit : (s.B + (2 * Q - 1) * P) - s.A + 1 =
        (s.B - s.A + 1) + (2 * Q - 1) * P := by omega
    have hlin : P + (2 * Q - 1) * P = 2 * (Q * P) := by
      have hsucc : 1 + (2 * Q - 1) = 2 * Q := by omega
      calc P + (2 * Q - 1) * P = (1 + (2 * Q - 1)) * P := by
            rw [Nat.add_mul, one_mul]
        _ = (2 * Q) * P := by rw [hsucc]
        _ = 2 * (Q * P) := by ring
    have hp2 : p ≤ 2 * N0 := by omega
    have hp2' : p ≤ 2 * (Q * P) := by simpa [N0] using hp2
    rw [hsplit]
    calc p ≤ 2 * (Q * P) := hp2'
      _ = P + (2 * Q - 1) * P := hlin.symm
      _ ≤ (s.B - s.A + 1) + (2 * Q - 1) * P :=
          Nat.add_le_add_right hlenP _
  let z : ZMod p := ((N0 : ℕ) : ZMod p) * r
  obtain ⟨W, hWlo, hWhi, hWlt, hWz⟩ :=
    exists_nat_rep_Icc_zmod p s.A (s.B + (2 * Q - 1) * P) hp.pos hlo_hi hlen z
  obtain ⟨a0, ha0M, hHlo, hHhi, hWdec⟩ :=
    exists_top_digit s.A s.B P (2 * Q - 1) W hPpos hAB hlenP hWlo hWhi
  let H : ℕ := W - P * a0
  have hHlo' : s.A ≤ H := by simpa [H] using hHlo
  have hHhi' : H ≤ s.B := by simpa [H] using hHhi
  obtain ⟨c, hcM, hHsum⟩ := stageAfter_cover Q A K H hQpowA hQ8 hKle hHlo' hHhi'
  have hcM' : ∀ q ∈ oddPrimes (2 * Q - 1), c q ≤ 2 * Q - 1 := by
    intro q hq
    exact hcM q (by simpa [hKeq] using hq)
  have hHsum' : H = ∑ q ∈ oddPrimes (2 * Q - 1), c q * (P / q) := by
    rw [hKeq] at hHsum
    simpa [P] using hHsum
  have hpowA : 2 ^ (A + 1) = 2 * 2 ^ A := by
    rw [pow_succ]
    ring
  have hc_lt : ∀ q ∈ oddPrimes (2 * Q - 1), c q < 2 ^ (A + 1) := by
    intro q hq
    have hqM := hcM' q hq
    have hlt : c q < 2 * 2 ^ A := by omega
    simpa [hpowA] using hlt
  have ha0_lt : a0 < 2 ^ (A + 1) := by
    have hlt : a0 < 2 * 2 ^ A := by omega
    simpa [hpowA] using hlt
  let f : ℕ → ℕ := fun q => if q = 1 then a0 else c q
  have hf1 : f 1 = a0 := by simp [f]
  have hfC : ∀ q ∈ oddPrimes (2 * Q - 1), f q = c q := by
    intro q hq
    have hqne : q ≠ 1 := by
      have h3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      omega
    simp [f, hqne]
  have hf_lt : ∀ q ∈ insert 1 (oddPrimes (2 * Q - 1)), f q < 2 ^ (A + 1) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hq1 | hqC
    · subst q
      simpa [hf1] using ha0_lt
    · have := hc_lt q hqC
      simpa [hfC q hqC] using this
  let D : Finset ℕ := Erdos311PoolSum.poolBitsUnified Q A f
  have hTW : f 1 * P + ∑ q ∈ oddPrimes (2 * Q - 1), f q * (P / q) = W := by
    have hsum_eq : (∑ q ∈ oddPrimes (2 * Q - 1), f q * (P / q)) = H := by
      rw [hHsum']
      apply Finset.sum_congr rfl
      intro q hq
      rw [hfC q hq]
    rw [hf1, hsum_eq]
    have hH : H = W - P * a0 := rfl
    rw [hH, Nat.mul_comm a0 P, Nat.add_comm]
    exact hWdec.symm
  have hDsub : D ⊆ structuredPool Q := by
    have hlog : A = Nat.log 2 Q := by
      rw [hQpowA]
      exact (Nat.log_pow (b := 2) (by norm_num) A).symm
    have hEq : D = poolBits Q A f := by
      dsimp [D]
      rfl
    rw [hEq]
    exact poolBits_subset_structuredPool Q A hlog f
  have hTWp : f 1 * oddPrimeProd (2 * Q - 1) +
      ∑ q ∈ oddPrimes (2 * Q - 1), f q * (oddPrimeProd (2 * Q - 1) / q) = W := by
    simpa [P] using hTW
  have hTWpQ : f 1 * Erdos311PoolSum.oddPrimeProd (2 * Q - 1) +
      ∑ q ∈ Erdos311PoolSum.oddPrimes (2 * Q - 1),
        f q * (Erdos311PoolSum.oddPrimeProd (2 * Q - 1) / q) = W := by
    simpa [Erdos311PoolSum.oddPrimeProd, Erdos311PoolSum.oddPrimes,
      oddPrimeProd, oddPrimes, P] using hTW
  have hReal := Erdos311PoolSum.sum_poolBitsUnified_inv_real Q A f hQpowA hQ8 hf_lt
  have hRealD : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) = (W : ℝ) / ((Q * P : ℕ) : ℝ) := by
    have h := hReal
    rw [hTWpQ] at h
    simpa [D, P, Erdos311PoolSum.oddPrimeProd, Erdos311PoolSum.oddPrimes,
      oddPrimeProd, oddPrimes] using h
  have hTge2 : 2 ≤ T := by
    have h35sub : ({3, 5} : Finset ℕ) ⊆ oddPrimes (2 * Q - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [oddPrimes, Finset.mem_filter, Finset.mem_Icc]
      rcases hx with rfl | rfl
      · exact ⟨⟨le_rfl, by omega⟩, by norm_num⟩
      · exact ⟨⟨by norm_num, by omega⟩, by norm_num⟩
    have hcardle := Finset.card_le_card h35sub
    have hcard : ({3, 5} : Finset ℕ).card = 2 := by decide
    rw [hcard] at hcardle
    dsimp [T, oddPrimeCount]
    exact hcardle
  have hWle : W ≤ (T - 1) * P + p := by omega
  have hWleR : (W : ℝ) ≤ ((T : ℝ) - 1) * (P : ℝ) + (p : ℝ) := by
    have hTge1 : 1 ≤ T := by omega
    calc (W : ℝ) ≤ (((T - 1) * P + p : ℕ) : ℝ) := by exact_mod_cast hWle
      _ = ((T : ℝ) - 1) * (P : ℝ) + (p : ℝ) := by
        push_cast
        rw [Nat.cast_sub hTge1]
        norm_num
  have hBound : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤
      ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / (N0 : ℝ) := by
    rw [hRealD]
    have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
    have hQPpos : (0 : ℝ) < (Q : ℝ) * (P : ℝ) := mul_pos hQposR hPposR
    have hN0R : (N0 : ℝ) = (Q : ℝ) * (P : ℝ) := by
      dsimp [N0]
      push_cast
      ring
    have hden : ((Q * P : ℕ) : ℝ) = (Q : ℝ) * (P : ℝ) := by
      push_cast
      ring
    rw [hden]
    have hstep : (W : ℝ) / ((Q : ℝ) * (P : ℝ)) ≤
        (((T : ℝ) - 1) * (P : ℝ) + (p : ℝ)) / ((Q : ℝ) * (P : ℝ)) :=
      div_le_div_of_nonneg_right hWleR (le_of_lt hQPpos)
    refine le_trans hstep ?_
    have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQposR
    have hPne : (P : ℝ) ≠ 0 := ne_of_gt hPposR
    have heq : (((T : ℝ) - 1) * (P : ℝ) + (p : ℝ)) / ((Q : ℝ) * (P : ℝ)) =
        ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / ((Q : ℝ) * (P : ℝ)) := by
      field_simp [hQne, hPne]
    rw [heq]
  have hZ := Erdos311PoolSum.sum_poolBitsUnified_inv_zmod p hp Q A f hQpowA hQ8 hf_lt hpdmax
  have hZ' : (((Q * P : ℕ)) : ZMod p) * (∑ d ∈ D, (d : ZMod p)⁻¹) = (W : ZMod p) := by
    have h := hZ
    rw [hTWpQ] at h
    simpa [D, P, Erdos311PoolSum.oddPrimeProd, Erdos311PoolSum.oddPrimes,
      oddPrimeProd, oddPrimes] using h
  have hEq : (((Q * P : ℕ)) : ZMod p) * (∑ d ∈ D, (d : ZMod p)⁻¹) =
      (((Q * P : ℕ)) : ZMod p) * r := by
    rw [hZ', hWz]
  have hnotdvd : ¬ p ∣ Q * P := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with hQd | hPd
    · have hQleQM : Q ≤ Q * (2 * Q - 1) := by
        calc Q = Q * 1 := (mul_one Q).symm
          _ ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_left Q (by omega)
      have hQpos : 0 < Q := by omega
      have hle : p ≤ Q := Nat.le_of_dvd hQpos hQd
      omega
    · have hMle : 2 * Q - 1 ≤ Q * (2 * Q - 1) := by
        calc 2 * Q - 1 = 1 * (2 * Q - 1) := (one_mul _).symm
          _ ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by omega)
      have hMlt : 2 * Q - 1 < p := lt_of_le_of_lt hMle hpdmax
      exact not_dvd_oddPrimeProd_of_lt_prime p (2 * Q - 1) hp hMlt hPd
  have hNne : (((Q * P : ℕ)) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ Q * P := (ZMod.natCast_eq_zero_iff (Q * P) p).mp h0
    exact hnotdvd hd
  have hsum : (∑ d ∈ D, (d : ZMod p)⁻¹) = r := by
    have h0 := congrArg (fun x : ZMod p => (((Q * P : ℕ)) : ZMod p)⁻¹ * x) hEq
    have hcancel : ∀ y : ZMod p,
        (((Q * P : ℕ)) : ZMod p)⁻¹ * ((((Q * P : ℕ)) : ZMod p) * y) = y := by
      intro y
      rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    simpa only [hcancel] using h0
  refine ⟨D, hDsub, hsum, ?_⟩
  simpa [T, N0, P] using hBound

end Erdos311LocalPool

namespace Erdos311Bridge

open Finset

lemma prod_primesIcc_one_pred_eq_two_mul_oddPrimeProd (Q : ℕ) (hQ : 256 ≤ Q) :
    (∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ))
      = 2 * (Erdos311LocalPool.oddPrimeProd (2 * Q - 1) : ℝ) := by
  have hset : (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime
      = insert 2 (Erdos311LocalPool.oddPrimes (2 * Q - 1)) := by
    ext x
    by_cases h2 : x = 2
    · subst x
      constructor
      · intro _
        exact Finset.mem_insert_self 2 _
      · intro _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, h2, false_or,
        Erdos311LocalPool.oddPrimes]
      constructor
      · rintro ⟨⟨h1, hx⟩, hp⟩
        have hx2 : 2 ≤ x := hp.two_le
        exact ⟨⟨by omega, hx⟩, hp⟩
      · rintro ⟨⟨h3, hx⟩, hp⟩
        exact ⟨⟨by omega, hx⟩, hp⟩
  have h2not : (2 : ℕ) ∉ Erdos311LocalPool.oddPrimes (2 * Q - 1) := by
    simp [Erdos311LocalPool.oddPrimes]
  rw [hset, Finset.prod_insert h2not]
  dsimp only [Erdos311LocalPool.oddPrimeProd]
  rw [Nat.cast_prod]
  norm_num

theorem hStruct_from_UniformInterval :
    ∀ (Q p : ℕ) (r : ZMod p),
      256 ≤ Q → (∃ k : ℕ, Q = 2 ^ k) →
      p.Prime → 3 ≤ p → Q * (2 * Q - 1) < p →
      (p : ℝ) ≤ (∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ)) →
      ∃ D : Finset ℕ,
        (∀ d ∈ D, 1 ≤ d ∧ d ≤ Q * (2 * Q - 1)) ∧
        (∑ d ∈ D, (d : ZMod p)⁻¹) = r ∧
        (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ 4 := by
  intro Q p r hQ256 hQpow hp hp3 hpd hPall
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hQ8 : 8 ≤ Q := by omega
  have hlogpow : Q = 2 ^ (Nat.log 2 Q) := by
    rcases hQpow with ⟨k, hk⟩
    rw [hk]
    rw [Nat.log_pow (b := 2) (by norm_num) k]
  set P : ℕ := Erdos311LocalPool.oddPrimeProd (2 * Q - 1) with hPdef
  set T : ℕ := Erdos311LocalPool.oddPrimeCount (2 * Q - 1) with hTdef
  set N0 : ℕ := Q * P with hN0def
  have hPposNat : 0 < P := by
    rw [hPdef]
    exact Erdos311LocalPool.oddPrimeProd_pos (2 * Q - 1)
  have hPall' : (p : ℝ) ≤ 2 * (P : ℝ) := by
    have hprod := prod_primesIcc_one_pred_eq_two_mul_oddPrimeProd Q hQ256
    calc (p : ℝ) ≤ ∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ) := hPall
      _ = 2 * (P : ℝ) := by simpa [P] using hprod
  have hp2N : 2 * N0 ≥ p := by
    have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPposNat
    have hQge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hle : (p : ℝ) ≤ ((2 * N0 : ℕ) : ℝ) := by
      rw [hN0def]
      push_cast
      nlinarith
    exact_mod_cast hle
  have hUni := Erdos311LocalPool.UniformInterval Q hQ8 hlogpow p hp hpd hp2N r
  obtain ⟨Dr, hsub, hinv, hcost⟩ := hUni
  have hbox : ∀ d ∈ Dr, 1 ≤ d ∧ d ≤ Q * (2 * Q - 1) := by
    intro d hd
    have hdS := hsub hd
    dsimp only [Erdos311LocalPool.structuredPool] at hdS
    rcases Finset.mem_union.mp hdS with hleft | hright
    · rw [Finset.mem_image] at hleft
      rcases hleft with ⟨b, hb, rfl⟩
      rw [Finset.mem_range] at hb
      have hb_le : b ≤ Nat.log 2 Q := by omega
      have hpowle : 2 ^ b ≤ Q := by
        rw [hlogpow]
        exact pow_le_pow_right' (by norm_num : 1 ≤ 2) hb_le
      have hQle : Q ≤ Q * (2 * Q - 1) := by
        calc Q = Q * 1 := (mul_one Q).symm
          _ ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_left Q (by omega)
      have hpos : 0 < 2 ^ b := pow_pos (by norm_num : 0 < 2) b
      exact ⟨by omega, le_trans hpowle hQle⟩
    · rw [Finset.mem_biUnion] at hright
      rcases hright with ⟨q, hq, hqimg⟩
      rw [Finset.mem_image] at hqimg
      rcases hqimg with ⟨b, hb, rfl⟩
      rw [Finset.mem_range] at hb
      dsimp only [Erdos311LocalPool.oddPrimes] at hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      have hqM : q ≤ 2 * Q - 1 := hq.1.2
      have hq3 : 3 ≤ q := hq.1.1
      have hqpos : 0 < q := by omega
      have hb_le : b ≤ Nat.log 2 Q := by omega
      have hpowle : 2 ^ b ≤ Q := by
        rw [hlogpow]
        exact pow_le_pow_right' (by norm_num : 1 ≤ 2) hb_le
      have hprodle : q * 2 ^ b ≤ (2 * Q - 1) * Q :=
        Nat.mul_le_mul hqM hpowle
      have hpos : 0 < q * 2 ^ b := Nat.mul_pos hqpos (pow_pos (by norm_num : 0 < 2) b)
      refine ⟨by omega, ?_⟩
      calc q * 2 ^ b ≤ (2 * Q - 1) * Q := hprodle
        _ = Q * (2 * Q - 1) := by ring
  have hTle : T ≤ 2 * Q := by
    rw [hTdef]
    dsimp only [Erdos311LocalPool.oddPrimeCount]
    calc (Erdos311LocalPool.oddPrimes (2 * Q - 1)).card
        ≤ (Finset.Icc 3 (2 * Q - 1)).card := by
          apply Finset.card_le_card
          intro x hx
          dsimp only [Erdos311LocalPool.oddPrimes] at hx
          exact (Finset.mem_filter.mp hx).1
      _ = 2 * Q - 3 := by simp; omega
      _ ≤ 2 * Q := by omega
  have hTleR : ((T : ℝ) - 1) ≤ 2 * (Q : ℝ) := by
    have hTcast : (T : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hTle
    linarith
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPposNat
  have hterm1 : ((T : ℝ) - 1) / (Q : ℝ) ≤ 2 := by
    calc ((T : ℝ) - 1) / (Q : ℝ) ≤ (2 * (Q : ℝ)) / (Q : ℝ) :=
          div_le_div_of_nonneg_right hTleR (le_of_lt hQposR)
      _ = 2 := by field_simp [ne_of_gt hQposR]
  have hterm2 : (p : ℝ) / (N0 : ℝ) ≤ 2 / (Q : ℝ) := by
    have hN0cast : (N0 : ℝ) = (Q : ℝ) * (P : ℝ) := by
      rw [hN0def]
      push_cast
      ring
    rw [hN0cast]
    calc (p : ℝ) / ((Q : ℝ) * (P : ℝ))
        ≤ (2 * (P : ℝ)) / ((Q : ℝ) * (P : ℝ)) :=
          div_le_div_of_nonneg_right hPall' (le_of_lt (mul_pos hQposR hPposR))
      _ = 2 / (Q : ℝ) := by field_simp [ne_of_gt hQposR, ne_of_gt hPposR]
  have hterm2le : 2 / (Q : ℝ) ≤ 2 / 256 := by
    have hQ256R : (256 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ256
    rw [div_le_div_iff₀ hQposR (by norm_num : (0 : ℝ) < 256)]
    nlinarith
  have hcost' : (∑ d ∈ Dr, (1 : ℝ) / (d : ℝ))
      ≤ ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / (N0 : ℝ) := by
    simpa only [T, P, N0] using hcost
  refine ⟨Dr, hbox, hinv, ?_⟩
  calc (∑ d ∈ Dr, (1 : ℝ) / (d : ℝ))
      ≤ ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / (N0 : ℝ) := hcost'
    _ ≤ 2 + 2 / (Q : ℝ) := add_le_add hterm1 hterm2
    _ ≤ 2 + 2 / 256 := by linarith
    _ ≤ 4 := by norm_num

end Erdos311Bridge

/- === appended DirectPoolOracle + FinalAssembly + bridge === -/

/-!
# Combined FinalAssembly + DirectPoolOracle bridge for Erdos 311

Combines the frozen bodies of `DirectPoolOracle.lean` (sha256
8bc3c816c261e2594ee3e386351f5e162430b0ee69ba0c9cac84d649872c7ff7, 2466 lines)
and `FinalAssembly.lean` (sha256
d743f0dca6b9a62a741d46e163ec62ec41d96230de6a2c5dd35d0f68a0bbeb4c, 1015 lines)
without altering proof contents, and adds the bridge theorem
`exactSmoothHeightBound_of_hStruct`.
-/

/- Provenance: DirectPoolOracle.lean body (lines 7-2466). -/
open Finset Real

namespace Erdos311DirectOracle

noncomputable def W (S : ℕ) : ℕ := Nat.floor (1000 * (Real.log (S : ℝ)) ^ (2 : ℕ))


open Finset

/-- The largest power of two not exceeding `p` (for `p > 0`). -/
def pow2Q (p : ℕ) : ℕ := 2 ^ Nat.log 2 p

/-- The pool of powers of two `1, 2, ..., 2 ^ Nat.log 2 p`. -/
def pow2Pool (p : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 p + 1)).image (fun b => 2 ^ b)

lemma pow2Q_pos (p : ℕ) : 0 < pow2Q p := by
  unfold pow2Q
  exact Nat.pow_pos (by norm_num)

lemma pow2Q_le_self {p : ℕ} (hp : p ≠ 0) : pow2Q p ≤ p := by
  unfold pow2Q
  exact Nat.pow_log_le_self 2 hp

lemma pow2Q_gt_half (p : ℕ) : p < 2 * pow2Q p := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
  have hpow : 2 ^ (Nat.log 2 p).succ = 2 * pow2Q p := by
    rw [show (Nat.log 2 p).succ = Nat.log 2 p + 1 by rfl, pow_succ, pow2Q, mul_comm]
  rwa [hpow] at h

lemma pow2Q_prime_ne {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : pow2Q p ≠ p := by
  unfold pow2Q
  intro h
  have h2 : (2 : ℕ) = p := (hp.pow_eq_iff.mp h).1
  omega

lemma pow2Q_ne_self_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : pow2Q p ≠ p :=
  pow2Q_prime_ne hp hp3

lemma pow2Q_lt_self {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : pow2Q p < p := by
  refine lt_of_le_of_ne (pow2Q_le_self hp.ne_zero) ?_
  exact pow2Q_prime_ne hp hp3

lemma mem_pow2Pool {p d : ℕ} :
    d ∈ pow2Pool p ↔ ∃ b, b ≤ Nat.log 2 p ∧ d = 2 ^ b := by
  unfold pow2Pool
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Finset.mem_range] at hb
    exact ⟨b, Nat.lt_succ_iff.mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), rfl⟩

lemma pow2Q_dvd_pool {p d : ℕ} (hd : d ∈ pow2Pool p) : d ∣ pow2Q p := by
  rw [mem_pow2Pool] at hd
  obtain ⟨b, hb, rfl⟩ := hd
  unfold pow2Q
  exact pow_dvd_pow 2 hb

/-- Binary expansion: every `N < 2 ^ (A + 1)` is the sum of `2 ^ j` over the
positions `j ≤ A` at which the `j`-th binary digit of `N` is `1`. -/
lemma sum_bits (A N : ℕ) (hN : N < 2 ^ (A + 1)) :
    ∑ j ∈ (Finset.range (A + 1)).filter
        (fun j => (N / 2 ^ j) % 2 = 1), 2 ^ j = N := by
  induction A generalizing N with
  | zero =>
      have hN2 : N < 2 := by simpa using hN
      have hN01 : N = 0 ∨ N = 1 := by omega
      rcases hN01 with rfl | rfl
      · norm_num
      · rw [Finset.sum_filter, Finset.range_one]
        norm_num
  | succ A ih =>
      set q := N / 2
      set b := N % 2
      have hN_eq : N = 2 * q + b := by
        dsimp [q, b]
        have h := Nat.div_add_mod N 2
        omega
      have hb_lt : b < 2 := Nat.mod_lt _ (by norm_num)
      have hN' : N < 2 ^ (A + 2) := by
        simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hN
      have hq_lt : q < 2 ^ (A + 1) := by
        have hpow : 2 ^ (A + 2) = 2 * 2 ^ (A + 1) := by
          rw [show A + 2 = (A + 1) + 1 by omega, pow_succ, mul_comm]
        omega
      have hdiv (k : ℕ) : N / 2 ^ (k + 1) = q / 2 ^ k := by
        dsimp [q]
        rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm]]
        rw [← Nat.div_div_eq_div_mul]
      have hsplit :
          (∑ j ∈ (Finset.range (A.succ + 1)).filter
              (fun j => (N / 2 ^ j) % 2 = 1), 2 ^ j)
            = (if (N / 2 ^ 0) % 2 = 1 then 2 ^ 0 else 0)
              + ∑ k ∈ Finset.range (A + 1),
                  (if (N / 2 ^ (k + 1)) % 2 = 1 then 2 ^ (k + 1) else 0) := by
        simp only [Finset.sum_filter]
        rw [show A.succ + 1 = (A + 1) + 1 by omega, Finset.sum_range_succ']
        rw [add_comm]
      have hzero : (if (N / 2 ^ 0) % 2 = 1 then (2 : ℕ) ^ 0 else 0) = b := by
        simp only [pow_zero, Nat.div_one]
        have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with hb | hb
        · rw [hb]
          have hb0 : N % 2 = 0 := by simpa [b] using hb
          simp [hb0]
        · rw [hb]
          have hb1 : N % 2 = 1 := by simpa [b] using hb
          simp [hb1]
      have hshift (k : ℕ) :
          (if (N / 2 ^ (k + 1)) % 2 = 1 then (2 : ℕ) ^ (k + 1) else 0)
            = 2 * (if (q / 2 ^ k) % 2 = 1 then (2 : ℕ) ^ k else 0) := by
        rw [hdiv k]
        by_cases h : (q / 2 ^ k) % 2 = 1
        · simp only [h, if_true]
          rw [pow_succ, mul_comm]
        · simp [h]
      have hinner :
          ∑ k ∈ Finset.range (A + 1),
              (if (N / 2 ^ (k + 1)) % 2 = 1 then (2 : ℕ) ^ (k + 1) else 0)
            = 2 * q := by
        simp_rw [hshift]
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter]
        exact ih q hq_lt
      rw [hsplit, hzero, hinner]
      omega

lemma zmod_inv_pow2_sub {p A j : ℕ} (hp : p.Prime) (hj : j ≤ A)
    (h2A : (((2 ^ A : ℕ) : ZMod p)) ≠ 0) :
    (((2 ^ (A - j) : ℕ) : ZMod p)⁻¹) =
      (((2 ^ j : ℕ) : ZMod p) * (((2 ^ A : ℕ) : ZMod p)⁻¹)) := by
  have : Fact p.Prime := ⟨hp⟩
  set a : ZMod p := ((2 ^ (A - j) : ℕ) : ZMod p)
  set b : ZMod p := ((2 ^ j : ℕ) : ZMod p)
  set c : ZMod p := ((2 ^ A : ℕ) : ZMod p)
  have hab : a * b = c := by
    dsimp [a, b, c]
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hj]
  apply inv_eq_of_mul_eq_one_right
  calc a * (b * c⁻¹) = (a * b) * c⁻¹ := by ring
    _ = c * c⁻¹ := by rw [hab]
    _ = 1 := mul_inv_cancel₀ h2A

lemma geom_half_sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

lemma geom_half_sum_le (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  rw [geom_half_sum_eq]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Every residue modulo an odd prime `p` is a sum of reciprocals of distinct
powers of two from `pow2Pool p`, and the total real reciprocal cost is at
most `2`. -/
theorem pow2_pool_covers (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (r : ZMod p) :
  ∃ D : Finset ℕ,
    (∀ d ∈ D, d ∈ pow2Pool p) ∧
    (∑ d ∈ D, ((d : ZMod p)⁻¹)) = r ∧
    (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set A := Nat.log 2 p with hA
  set Q := pow2Q p with hQ
  have hQeq : Q = 2 ^ A := by
    rw [hQ, pow2Q, ← hA]
  have hQpos : 0 < Q := by simpa [hQ] using pow2Q_pos p
  have hQlt : Q < p := by simpa [hQ] using pow2Q_lt_self hp hp3
  have hQneZ : (Q : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ Q := (ZMod.natCast_eq_zero_iff Q p).mp hzero
    have hle : p ≤ Q := Nat.le_of_dvd hQpos hdvd
    omega
  let N := (r * (Q : ZMod p)).val
  have hNltp : N < p := ZMod.val_lt (r * (Q : ZMod p))
  have hNlt : N < 2 ^ (A + 1) := by
    have hhalf : p < 2 * Q := by simpa [hQ] using pow2Q_gt_half p
    have hpow : 2 ^ (A + 1) = 2 * Q := by
      rw [hQeq, pow_succ, mul_comm]
    omega
  let bits : Finset ℕ :=
    (Finset.range (A + 1)).filter (fun j => (N / 2 ^ j) % 2 = 1)
  have hbinsum : ∑ j ∈ bits, 2 ^ j = N := sum_bits A N hNlt
  have hNcast : (N : ZMod p) = r * (Q : ZMod p) := by
    dsimp [N]
    exact ZMod.natCast_zmod_val (r * (Q : ZMod p))
  let D : Finset ℕ := bits.image (fun j => 2 ^ (A - j))
  have hDsub : ∀ d ∈ D, d ∈ pow2Pool p := by
    intro d hd
    simp only [D, Finset.mem_image] at hd
    obtain ⟨j, hj, rfl⟩ := hd
    rw [mem_pow2Pool]
    exact ⟨A - j, Nat.sub_le A j, rfl⟩
  refine ⟨D, hDsub, ?_, ?_⟩
  · have hDsum :
        (∑ d ∈ D, ((d : ZMod p)⁻¹))
          = ∑ j ∈ bits, (((2 ^ (A - j) : ℕ) : ZMod p)⁻¹) := by
      dsimp [D]
      rw [Finset.sum_image]
      intro j1 hj1 j2 hj2 h
      have hj1' : j1 ∈ bits := hj1
      have hj2' : j2 ∈ bits := hj2
      have hj1A : j1 ≤ A := by
        have hh := (Finset.mem_filter.mp hj1').1
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hj2A : j2 ≤ A := by
        have hh := (Finset.mem_filter.mp hj2').1
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have h' := Nat.pow_right_injective (a := 2) (by norm_num : 2 ≤ 2) h
      omega
    rw [hDsum]
    have h2A_ne : (((2 ^ A : ℕ) : ZMod p)) ≠ 0 := by
      have : ((2 ^ A : ℕ) : ZMod p) = (Q : ZMod p) := by rw [hQeq]
      rw [this]
      exact hQneZ
    have hper : ∀ j ∈ bits,
        (((2 ^ (A - j) : ℕ) : ZMod p)⁻¹)
          = (((2 ^ j : ℕ) : ZMod p) * ((Q : ZMod p)⁻¹)) := by
      intro j hj
      simp only [bits, Finset.mem_filter, Finset.mem_range] at hj
      have hjA : j ≤ A := Nat.lt_succ_iff.mp hj.1
      have h := zmod_inv_pow2_sub (p := p) (A := A) (j := j) hp hjA h2A_ne
      have hQcast : ((2 ^ A : ℕ) : ZMod p) = (Q : ZMod p) := by rw [hQeq]
      simpa [hQcast] using h
    calc
      (∑ j ∈ bits, (((2 ^ (A - j) : ℕ) : ZMod p)⁻¹))
          = ∑ j ∈ bits, (((2 ^ j : ℕ) : ZMod p) * ((Q : ZMod p)⁻¹)) := by
              exact Finset.sum_congr rfl hper
      _ = (∑ j ∈ bits, ((2 ^ j : ℕ) : ZMod p)) * ((Q : ZMod p)⁻¹) := by
              rw [Finset.sum_mul]
      _ = (N : ZMod p) * ((Q : ZMod p)⁻¹) := by
              congr 1
              rw [← Nat.cast_sum, hbinsum]
      _ = (r * (Q : ZMod p)) * ((Q : ZMod p)⁻¹) := by rw [hNcast]
      _ = r := by
              rw [mul_assoc, mul_inv_cancel₀ hQneZ, mul_one]
  · have hnonneg : ∀ d ∈ pow2Pool p, d ∉ D → 0 ≤ (1 : ℝ) / (d : ℝ) := by
      intro d hd _
      positivity
    calc
      (∑ d ∈ D, (1 : ℝ) / (d : ℝ))
          ≤ ∑ d ∈ pow2Pool p, (1 : ℝ) / (d : ℝ) := by
              exact Finset.sum_le_sum_of_subset_of_nonneg hDsub hnonneg
      _ = ∑ b ∈ Finset.range (A + 1), (1 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
              dsimp [pow2Pool]
              rw [Finset.sum_image]
              intro x _ y _ h
              exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
      _ = ∑ b ∈ Finset.range (A + 1), (1 / 2 : ℝ) ^ b := by
              apply Finset.sum_congr rfl
              intro b _
              rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
      _ ≤ 2 := by
              exact geom_half_sum_le (A + 1)


namespace Schedule

open Finset Real

/-! ## 1. Power-of-two schedule -/

/-- For every real `u >= 17` there is a power of two `Q = 2^k` with
`256 <= Q` and `8u <= Q < 16u`. -/
theorem pow2_schedule_exists (u : ℝ) (hu : 17 ≤ u) :
    ∃ k : ℕ, let Q : ℕ := 2 ^ k; 256 ≤ Q ∧ 8 * u ≤ (Q : ℝ) ∧ (Q : ℝ) < 16 * u := by
  by_cases h32 : (32 : ℝ) ≤ u
  · let X : ℕ := ⌈8 * u⌉₊
    have hX_ge : 256 ≤ X := by
      have h8 : (256 : ℝ) ≤ 8 * u := by linarith
      have hceil : ⌈(256 : ℝ)⌉₊ ≤ ⌈8 * u⌉₊ := Nat.ceil_mono h8
      simpa [X] using hceil
    have hX1 : 1 < X := by omega
    let k : ℕ := Nat.clog 2 X
    have hkpos : 0 < k := Nat.clog_pos (by norm_num : 1 < 2) hX1
    have hX_le_pow : X ≤ 2 ^ k := Nat.le_pow_clog (by norm_num : 1 < 2) X
    have hpow_pred_lt : 2 ^ (k - 1) < X :=
      Nat.pow_pred_clog_lt_self 2 hX1
    -- `8u <= X`
    have h8u_le_X : 8 * u ≤ (X : ℝ) := Nat.le_ceil (8 * u)
    -- `X < 8u + 1`, hence `(X - 1 : ℝ) < 8u`
    have hX_lt : (X : ℝ) < 8 * u + 1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * u)
    have hXm1_lt : ((X - 1 : ℕ) : ℝ) < 8 * u := by
      have hsub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ X)]
        norm_num
      linarith
    refine ⟨k, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · -- 256 ≤ 2^k
      omega
    · -- 8u ≤ 2^k
      have hXpow : (X : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hX_le_pow
      exact le_trans h8u_le_X hXpow
    · -- 2^k < 16u
      have hk_eq : k = (k - 1) + 1 := by omega
      have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [hk_eq]
        rw [pow_succ, mul_comm]
      have hpred_le : 2 ^ (k - 1) ≤ X - 1 := by omega
      have hQ_le : (2 ^ k : ℕ) ≤ 2 * (X - 1) := by
        rw [hpow_eq]
        omega
      have hQ_leR : ((2 ^ k : ℕ) : ℝ) ≤ 2 * ((X - 1 : ℕ) : ℝ) := by
        exact_mod_cast hQ_le
      change ((2 ^ k : ℕ) : ℝ) < 16 * u
      have hlt : 2 * ((X - 1 : ℕ) : ℝ) < 16 * u := by linarith
      exact lt_of_le_of_lt hQ_leR hlt
  · -- `17 <= u < 32`; take `Q = 2^8 = 256`.
    refine ⟨8, ?_⟩
    have hu32 : u < 32 := lt_of_not_ge h32
    refine ⟨by norm_num, ?_, ?_⟩
    · norm_num
      linarith
    · norm_num
      linarith

/-! ## 2. The `dmax` estimate -/

/-- `Q (2Q - 1) < 512 u^2` when `8u <= Q < 16u` and `2 <= u`. -/
theorem dmax_lt_512_sq (Q : ℕ) (u : ℝ) (hu2 : 2 ≤ u)
    (hQ8 : 8 * u ≤ (Q : ℝ)) (hQ16 : (Q : ℝ) < 16 * u) :
    (Q : ℝ) * (2 * (Q : ℝ) - 1) < 512 * u ^ 2 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by nlinarith
  have h16u : 0 < 16 * u := by linarith
  have hQ2 : (Q : ℝ) ^ 2 < (16 * u) ^ 2 := by
    have hdiff : 0 < 16 * u - (Q : ℝ) := by linarith
    have hsum : 0 < 16 * u + (Q : ℝ) := by linarith
    have hprod : 0 < (16 * u - (Q : ℝ)) * (16 * u + (Q : ℝ)) := mul_pos hdiff hsum
    nlinarith
  have hlin : (Q : ℝ) * (2 * (Q : ℝ) - 1) < 2 * (Q : ℝ) ^ 2 := by
    have hfactor : 2 * (Q : ℝ) - 1 < 2 * (Q : ℝ) := by linarith
    have := mul_lt_mul_of_pos_left hfactor hQpos
    nlinarith
  nlinarith

/-! ## 3. Height `W L` and comparison with `exp L` -/

/-- The height cutoff `W L = floor (1000 L^2)`. -/
noncomputable def W (L : ℝ) : ℕ := ⌊1000 * L ^ 2⌋₊

@[simp] theorem W_def (L : ℝ) : W L = ⌊1000 * L ^ 2⌋₊ := rfl

theorem W_ge_billion (L : ℝ) (hL : 1000 ≤ L) : 10 ^ 9 ≤ W L := by
  rw [W_def]
  apply Nat.le_floor
  have hLnn : 0 ≤ L := by linarith
  have hsq : (1000 : ℝ) ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_le_mul hL hL (by norm_num : (0 : ℝ) ≤ 1000) hLnn]
  have hmain : ((10 ^ 9 : ℕ) : ℝ) ≤ 1000 * L ^ 2 := by
    norm_num
    nlinarith
  exact hmain

/-- Every integer `p >= W L` (with `L >= 1000`) is at least `10^9`, hence
`log p >= 16`. -/
theorem log_ge_16_of_ge_W (L : ℝ) (hL : 1000 ≤ L) (p : ℕ) (hWp : W L ≤ p) :
    16 ≤ Real.log (p : ℝ) := by
  have hp_ge : 10 ^ 9 ≤ p := le_trans (W_ge_billion L hL) hWp
  have hp_pos_nat : 0 < p := lt_of_lt_of_le (by norm_num) hp_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hexp16 : Real.exp 16 < (10 ^ 9 : ℝ) := by
    have hEq : Real.exp 16 = (Real.exp 1) ^ 16 := by
      have h := Real.exp_natCast_mul 16 (1 : ℝ)
      simpa only [Nat.cast_ofNat, mul_one] using h
    rw [hEq]
    have hbase : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpow : (Real.exp 1) ^ 16 < (3 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ hbase (le_of_lt (Real.exp_pos 1)) (by norm_num : (16 : ℕ) ≠ 0)
    have h3 : (3 : ℝ) ^ 16 = 43046721 := by norm_num
    rw [h3] at hpow
    norm_num
    linarith
  have hp_geR : (10 ^ 9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
  have hexp_lt_p : Real.exp 16 < (p : ℝ) := lt_of_lt_of_le hexp16 hp_geR
  have hlog := Real.log_lt_log (Real.exp_pos 16) hexp_lt_p
  rw [Real.log_exp] at hlog
  exact le_of_lt hlog

/-- Elementary exponential lower bound: `(L/4)^8 <= exp L`. -/
theorem quarter_pow_eight_le_exp (L : ℝ) (hL : 0 ≤ L) :
    (L / 4) ^ 8 ≤ Real.exp L := by
  have hx : L / 4 ≤ Real.exp (L / 8) := by
    have h := Real.two_mul_le_exp (x := L / 8)
    have hcalc : 2 * (L / 8) = L / 4 := by ring
    rwa [hcalc] at h
  have hpow : (L / 4) ^ 8 ≤ (Real.exp (L / 8)) ^ 8 := by
    exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ L / 4) hx 8
  have hexp : (Real.exp (L / 8)) ^ 8 = Real.exp L := by
    rw [show (Real.exp (L / 8)) ^ 8 = Real.exp (8 * (L / 8)) from
      (Real.exp_natCast_mul 8 (L / 8)).symm]
    congr 1
    ring
  rwa [hexp] at hpow

/-- For `L >= 1000`, `1000 L^4 <= exp L`. -/
theorem thousand_mul_pow_four_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (1000 : ℝ) * L ^ 4 ≤ Real.exp L := by
  have hLnn : 0 ≤ L := by linarith
  have hbase := quarter_pow_eight_le_exp L hLnn
  have hL4_ge : (1000 : ℝ) ^ 4 ≤ L ^ 4 := by
    exact pow_le_pow_left₀ (by norm_num) hL 4
  have hL4_nonneg : 0 ≤ L ^ 4 := by positivity
  have hkey : (65536000 : ℝ) ≤ L ^ 4 := by
    have h1000 : (1000 : ℝ) ^ 4 = 1000000000000 := by norm_num
    linarith
  have hmul : (65536000 : ℝ) * L ^ 4 ≤ L ^ 4 * L ^ 4 :=
    mul_le_mul_of_nonneg_right hkey hL4_nonneg
  have hquarter : (L / 4) ^ 8 = L ^ 4 * L ^ 4 / 65536 := by
    ring
  have htarget : (1000 : ℝ) * L ^ 4 ≤ (L / 4) ^ 8 := by
    rw [hquarter]
    have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 65536)
    have hcoef : ((65536000 : ℝ) * L ^ 4) / 65536 = 1000 * L ^ 4 := by ring
    rwa [hcoef] at hdiv
  exact le_trans htarget hbase

/-- For `L >= 1000`, `10^6 L^4 <= exp L` (needed for `W^2 <= exp L`). -/
theorem million_mul_pow_four_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (1000000 : ℝ) * L ^ 4 ≤ Real.exp L := by
  have hLnn : 0 ≤ L := by linarith
  have hbase := quarter_pow_eight_le_exp L hLnn
  have hL4_ge : (1000 : ℝ) ^ 4 ≤ L ^ 4 := by
    exact pow_le_pow_left₀ (by norm_num) hL 4
  have hL4_nonneg : 0 ≤ L ^ 4 := by positivity
  have hkey : (65536000000 : ℝ) ≤ L ^ 4 := by
    have h1000 : (1000 : ℝ) ^ 4 = 1000000000000 := by norm_num
    linarith
  have hmul : (65536000000 : ℝ) * L ^ 4 ≤ L ^ 4 * L ^ 4 :=
    mul_le_mul_of_nonneg_right hkey hL4_nonneg
  have hquarter : (L / 4) ^ 8 = L ^ 4 * L ^ 4 / 65536 := by ring
  have htarget : (1000000 : ℝ) * L ^ 4 ≤ (L / 4) ^ 8 := by
    rw [hquarter]
    have hdiv := div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 65536)
    have hcoef : ((65536000000 : ℝ) * L ^ 4) / 65536 = 1000000 * L ^ 4 := by ring
    rwa [hcoef] at hdiv
  exact le_trans htarget hbase

theorem W_le_exp (L : ℝ) (hL : 1000 ≤ L) : (W L : ℝ) ≤ Real.exp L := by
  have hW_le : (W L : ℝ) ≤ 1000 * L ^ 2 := by
    rw [W_def]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
  have hpoly : (1000 : ℝ) * L ^ 2 ≤ Real.exp L := by
    have hp4 := thousand_mul_pow_four_le_exp L hL
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hL2_le : L ^ 2 ≤ L ^ 4 := by
      have hL2_nonneg : 0 ≤ L ^ 2 := by positivity
      calc L ^ 2 = L ^ 2 * 1 := by ring
        _ ≤ L ^ 2 * L ^ 2 := by
          exact mul_le_mul_of_nonneg_left (by nlinarith) hL2_nonneg
        _ = L ^ 4 := by ring
    nlinarith
  linarith

theorem W_mul_L_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) * L ≤ Real.exp L := by
  have hW_le : (W L : ℝ) ≤ 1000 * L ^ 2 := by
    rw [W_def]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
  have hp4 := thousand_mul_pow_four_le_exp L hL
  have hLnn : 0 ≤ L := by linarith
  have hpoly : (W L : ℝ) * L ≤ (1000 : ℝ) * L ^ 4 := by
    have h1 : (W L : ℝ) * L ≤ (1000 * L ^ 2) * L :=
      mul_le_mul_of_nonneg_right hW_le hLnn
    have h2 : (1000 * L ^ 2) * L = (1000 : ℝ) * L ^ 3 := by ring
    have h3 : (1000 : ℝ) * L ^ 3 ≤ (1000 : ℝ) * L ^ 4 := by
      have hL3_nonneg : 0 ≤ L ^ 3 := by positivity
      have hL3_le : L ^ 3 ≤ L ^ 4 := by
        calc L ^ 3 = L ^ 3 * 1 := by ring
          _ ≤ L ^ 3 * L := by
            exact mul_le_mul_of_nonneg_left (by linarith) hL3_nonneg
          _ = L ^ 4 := by ring
      nlinarith
    linarith
  linarith

theorem W_mul_L_sq_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) * L ^ 2 ≤ Real.exp L := by
  have hW_le : (W L : ℝ) ≤ 1000 * L ^ 2 := by
    rw [W_def]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
  have hp4 := thousand_mul_pow_four_le_exp L hL
  have hLsq_nonneg : 0 ≤ L ^ 2 := by positivity
  have h1 : (W L : ℝ) * L ^ 2 ≤ (1000 * L ^ 2) * L ^ 2 :=
    mul_le_mul_of_nonneg_right hW_le hLsq_nonneg
  have h2 : (1000 * L ^ 2) * L ^ 2 = (1000 : ℝ) * L ^ 4 := by ring
  linarith

theorem W_sq_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) ^ 2 ≤ Real.exp L := by
  have hW_le : (W L : ℝ) ≤ 1000 * L ^ 2 := by
    rw [W_def]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
  have hW_nonneg : 0 ≤ (W L : ℝ) := by positivity
  have h1 : (W L : ℝ) ^ 2 ≤ (1000 * L ^ 2) ^ 2 :=
    pow_le_pow_left₀ hW_nonneg hW_le 2
  have h2 : (1000 * L ^ 2) ^ 2 = (1000000 : ℝ) * L ^ 4 := by ring
  have hm := million_mul_pow_four_le_exp L hL
  linarith

theorem thousand_mul_W_mul_L_le_exp (L : ℝ) (hL : 1000 ≤ L) :
    (1000 : ℝ) * ((W L : ℝ) * L) ≤ Real.exp L := by
  have hW_le : (W L : ℝ) ≤ 1000 * L ^ 2 := by
    rw [W_def]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 1000 * L ^ 2)
  have hp4 := thousand_mul_pow_four_le_exp L hL
  have hLnn : 0 ≤ L := by linarith
  have h1 : (W L : ℝ) * L ≤ (1000 : ℝ) * L ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hW_le hLnn
    have hcalc : (1000 * L ^ 2) * L = (1000 : ℝ) * L ^ 3 := by ring
    linarith
  have h2 : (1000 : ℝ) * ((W L : ℝ) * L) ≤ (1000 : ℝ) * ((1000 : ℝ) * L ^ 3) := by
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : (1000 : ℝ) * ((1000 : ℝ) * L ^ 3) = 1000000 * L ^ 3 := by ring
  have h4 : (1000000 : ℝ) * L ^ 3 ≤ (1000 : ℝ) * L ^ 4 := by
    have hL3_nonneg : 0 ≤ L ^ 3 := by positivity
    have hcoef : (1000000 : ℝ) ≤ 1000 * L := by linarith
    have := mul_le_mul_of_nonneg_right hcoef hL3_nonneg
    have hcalc : (1000 * L) * L ^ 3 = (1000 : ℝ) * L ^ 4 := by ring
    linarith
  linarith

theorem W_div_exp_le_one (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) / Real.exp L ≤ 1 := by
  have hS : 0 < Real.exp L := Real.exp_pos L
  rw [div_le_one hS]
  exact W_le_exp L hL

theorem W_mul_L_div_exp_le_one (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) * L / Real.exp L ≤ 1 := by
  have hS : 0 < Real.exp L := Real.exp_pos L
  rw [div_le_one hS]
  exact W_mul_L_le_exp L hL

theorem W_mul_L_sq_div_exp_le_one (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) * L ^ 2 / Real.exp L ≤ 1 := by
  have hS : 0 < Real.exp L := Real.exp_pos L
  rw [div_le_one hS]
  exact W_mul_L_sq_le_exp L hL

theorem W_sq_div_exp_le_one (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) ^ 2 / Real.exp L ≤ 1 := by
  have hS : 0 < Real.exp L := Real.exp_pos L
  rw [div_le_one hS]
  exact W_sq_le_exp L hL

theorem thousand_mul_W_mul_L_div_exp_le_one (L : ℝ) (hL : 1000 ≤ L) :
    (1000 : ℝ) * ((W L : ℝ) * L) / Real.exp L ≤ 1 := by
  have hS : 0 < Real.exp L := Real.exp_pos L
  rw [div_le_one hS]
  exact thousand_mul_W_mul_L_le_exp L hL

/-- Bundled polynomial-vs-exponential smallness of `W L` for `L >= 1000`. -/
theorem poly_div_exp_small (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) / Real.exp L ≤ 1 ∧
    (W L : ℝ) * L / Real.exp L ≤ 1 ∧
    1000 * ((W L : ℝ) * L) / Real.exp L ≤ 1 := by
  exact ⟨W_div_exp_le_one L hL, W_mul_L_div_exp_le_one L hL,
    thousand_mul_W_mul_L_div_exp_le_one L hL⟩

/-- Stronger bundled form, including `(W L)^2 <= exp L`. -/
theorem poly_div_exp_small_strong (L : ℝ) (hL : 1000 ≤ L) :
    (W L : ℝ) / Real.exp L ≤ 1 ∧
    (W L : ℝ) * L / Real.exp L ≤ 1 ∧
    (W L : ℝ) ^ 2 / Real.exp L ≤ 1 ∧
    1000 * ((W L : ℝ) * L) / Real.exp L ≤ 1 := by
  exact ⟨W_div_exp_le_one L hL, W_mul_L_div_exp_le_one L hL,
    W_sq_div_exp_le_one L hL, thousand_mul_W_mul_L_div_exp_le_one L hL⟩

/-! ## 4. Chebyshev theta upper bound -/

/-- The prime sum over `Icc 0 floor S` is exactly `Chebyshev.theta S`. -/
theorem theta_prime_sum_eq_theta (S : ℝ) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 0 ⌊S⌋₊), Real.log p) =
      Chebyshev.theta S := by
  rw [Chebyshev.theta_eq_sum_Icc]

/-- Chebyshev's upper bound `sum_{p <= S, p prime} log p <= log 4 * S`. -/
theorem theta_prime_sum_le (S : ℝ) (hS : 0 ≤ S) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 0 ⌊S⌋₊), Real.log p)
      ≤ Real.log 4 * S := by
  rw [theta_prime_sum_eq_theta]
  exact Chebyshev.theta_le_log4_mul_x hS

/-- The same prime sum over `Finset.range (N + 1)` equals `theta (N : ℝ)`. -/
theorem sum_log_primes_eq_theta (N : ℕ) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), Real.log p) =
      Chebyshev.theta (N : ℝ) := by
  have hI : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext x
    simp
  rw [← hI]
  simpa using theta_prime_sum_eq_theta (N : ℝ)

/-- Chebyshev's upper bound in range form. -/
theorem sum_log_primes_le_log4 (N : ℕ) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), Real.log p)
      ≤ Real.log 4 * (N : ℝ) := by
  have hI : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext x
    simp
  have h := theta_prime_sum_le (N : ℝ) (by positivity)
  rw [← hI]
  simpa using h


/-! ## 5. Optional Chebyshev theta lower bounds -/

/-- Explicit lower bound `θ 256 >= 64`, witnessed by the primes at most `83`
(whose product exceeds `3^64 > e^64`). -/
lemma theta_256_ge_64 : (64 : ℝ) ≤ Chebyshev.theta 256 := by
  rw [Chebyshev.theta_eq_sum_Icc]
  let S : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}
  let T : Finset ℕ := Finset.filter Nat.Prime (Finset.Icc 0 ⌊(256 : ℝ)⌋₊)
  have hSsub : S ⊆ T := by
    intro p hp
    dsimp [T]
    have hp' : p ∈ S := hp
    fin_cases hp' <;> norm_num
  have hnonneg : ∀ p ∈ T, 0 ≤ Real.log p := by
    intro p hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
  have hsum_le : (∑ p ∈ S, Real.log p) ≤ ∑ p ∈ T, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub (by
      intro p hp hpS
      exact hnonneg p hp)
  have hlog_eq : (∑ p ∈ S, Real.log p) = Real.log (∏ p ∈ S, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    have hp' : p ∈ S := hp
    fin_cases hp' <;> norm_num
  have hbig : (3 : ℝ) ^ 64 < ∏ p ∈ S, (p : ℝ) := by
    norm_num [S]
  have hexp_lt : Real.exp 64 < ∏ p ∈ S, (p : ℝ) := by
    have hEq : Real.exp 64 = (Real.exp 1) ^ 64 := by
      have h := Real.exp_natCast_mul 64 (1 : ℝ)
      simpa only [Nat.cast_ofNat, mul_one] using h
    rw [hEq]
    have hbase : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpow : (Real.exp 1) ^ 64 < (3 : ℝ) ^ 64 :=
      pow_lt_pow_left₀ hbase (le_of_lt (Real.exp_pos 1)) (by norm_num : (64 : ℕ) ≠ 0)
    exact lt_trans hpow hbig
  have hlog := Real.log_lt_log (Real.exp_pos 64) hexp_lt
  rw [Real.log_exp] at hlog
  have hmain : (64 : ℝ) ≤ ∑ p ∈ S, Real.log p := by
    rw [hlog_eq]
    exact le_of_lt hlog
  exact le_trans hmain hsum_le


noncomputable def Lb (x : ℝ) : ℝ :=
  2 * x * Real.log 2 - Real.log (2 * x + 1) - 2 * Real.sqrt (2 * x) * Real.log (2 * x)

lemma sqrt_two_lt_nine_fifths : Real.sqrt 2 < (9 / 5 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma sqrt512_le : Real.sqrt 512 ≤ (2263 / 100 : ℝ) := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

lemma log512_eq : Real.log (512 : ℝ) = 9 * Real.log 2 := by
  rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
  norm_num

lemma log513_le : Real.log (513 : ℝ) ≤ 9 * Real.log 2 + 1 / 512 := by
  have h : (513 : ℝ) = 512 * (1 + 1 / 512) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]
  rw [log512_eq]
  have hle : Real.log (1 + (1 / 512 : ℝ)) ≤ (1 / 512 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (x := (1 + (1 / 512 : ℝ))) (by norm_num)
    linarith
  linarith

lemma Lb_base : (64 : ℝ) ≤ Lb 256 := by
  unfold Lb
  have hln_low := Real.log_two_gt_d9
  have hln_high := Real.log_two_lt_d9
  have hsq := sqrt512_le
  have h513 := log513_le
  have h1 : (2 * (256 : ℝ) + 1) = 513 := by norm_num
  have h2 : (2 * (256 : ℝ)) = 512 := by norm_num
  rw [h1, h2]
  rw [log512_eq]
  have hcoef : 0 ≤ (512 : ℝ) - 18 * Real.sqrt 512 := by nlinarith [hsq]
  have hcoef_low : (10466 / 100 : ℝ) ≤ (512 : ℝ) - 18 * Real.sqrt 512 := by nlinarith [hsq]
  have hterm : (10466 / 100 : ℝ) * 0.6931471803 ≤
      ((512 : ℝ) - 18 * Real.sqrt 512) * Real.log 2 := by nlinarith [hcoef_low, hln_low, hcoef]
  have h513' : Real.log (513 : ℝ) ≤ 9 * (0.6931471808 : ℝ) + 1 / 512 := by nlinarith [h513, hln_high]
  have hnum : (10466 / 100 : ℝ) * 0.6931471803 - (9 * 0.6931471808 + 1 / 512) ≥ 64 := by norm_num
  have hreshape : ((512 : ℝ) - 18 * Real.sqrt 512) * Real.log 2 - Real.log (513 : ℝ)
      = (512 * Real.log 2 - Real.log (513 : ℝ) - 2 * Real.sqrt 512 * (9 * Real.log 2)) := by ring
  linarith


lemma Lb_double (x : ℝ) (hx : 256 ≤ x) : 2 * Lb x ≤ Lb (2 * x) := by
  have hs : Real.sqrt (2 * (2 * x)) = Real.sqrt 2 * Real.sqrt (2 * x) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (2 * x)]
  have hlog2x_eq : Real.log (2 * (2 * x)) = Real.log 2 + Real.log (2 * x) := by
    exact Real.log_mul (by norm_num) (by linarith)
  have hdiff : Lb (2 * x) - 2 * Lb x =
      2 * Real.log (2 * x + 1) - Real.log (4 * x + 1)
      + (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) * Real.log (2 * x)
      - 2 * Real.sqrt 2 * Real.sqrt (2 * x) * Real.log 2 := by
    unfold Lb
    rw [hs, hlog2x_eq]
    have harg : 2 * (2 * x) + 1 = 4 * x + 1 := by ring
    rw [harg]
    ring
  have hlog2x : 9 * Real.log 2 ≤ Real.log (2 * x) := by
    have h512le : (512 : ℝ) ≤ 2 * x := by linarith
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 512) h512le
    rwa [log512_eq] at h
  have hfirst : Real.log (4 * x + 1) ≤ 2 * Real.log (2 * x + 1) := by
    have hp : (0:ℝ) < 2 * x + 1 := by linarith
    have hle2 : 4 * x + 1 ≤ (2 * x + 1) ^ 2 := by nlinarith [sq_nonneg (2 * x)]
    have h := Real.log_le_log (by linarith : (0:ℝ) < 4 * x + 1) hle2
    rw [Real.log_pow] at h
    simpa using h
  have hs_nonneg : 0 ≤ Real.sqrt (2 * x) := Real.sqrt_nonneg _
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef : 0 ≤ 4 - 2 * Real.sqrt 2 := by
    nlinarith [sqrt_two_lt_nine_fifths, hsqrt2_nonneg]
  have hmiddle : (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) * (9 * Real.log 2) ≤
      (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) * Real.log (2 * x) := by
    have hcoefs : 0 ≤ (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) := mul_nonneg hcoef hs_nonneg
    exact mul_le_mul_of_nonneg_left hlog2x hcoefs
  have hcoefnonneg : 0 ≤ 36 - 20 * Real.sqrt 2 := by
    nlinarith [sqrt_two_lt_nine_fifths]
  have hlast : 0 ≤ (36 - 20 * Real.sqrt 2) * Real.sqrt (2 * x) * Real.log 2 := by
    exact mul_nonneg (mul_nonneg hcoefnonneg hs_nonneg) hlog2pos.le
  have hcombine : (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) * (9 * Real.log 2)
      - 2 * Real.sqrt 2 * Real.sqrt (2 * x) * Real.log 2
      = (36 - 20 * Real.sqrt 2) * Real.sqrt (2 * x) * Real.log 2 := by ring
  have hD : 0 ≤ 2 * Real.log (2 * x + 1) - Real.log (4 * x + 1)
      + (4 - 2 * Real.sqrt 2) * Real.sqrt (2 * x) * Real.log (2 * x)
      - 2 * Real.sqrt 2 * Real.sqrt (2 * x) * Real.log 2 := by
    linarith [hfirst, hmiddle, hlast, hcombine]
  linarith [hdiff, hD]


lemma Lb_le_theta (Q : ℕ) : Lb (Q : ℝ) ≤ Chebyshev.theta (2 * (Q : ℝ)) := by
  have h := Chebyshev.theta_ge (2 * Q)
  have hcast : ((2 * Q : ℕ) : ℝ) = 2 * (Q : ℝ) := by push_cast; ring
  rw [hcast] at h
  simpa [Lb] using h

lemma Lb_pow_aux (n : ℕ) :
    (1 / 4 : ℝ) * ((2 ^ (n + 8) : ℕ) : ℝ) ≤ Lb ((2 ^ (n + 8) : ℕ) : ℝ) := by
  induction n with
  | zero =>
      norm_num
      exact Lb_base
  | succ n ih =>
      have hge : (256 : ℝ) ≤ ((2 ^ (n + 8) : ℕ) : ℝ) := by
        have hle : 8 ≤ n + 8 := by omega
        have hpow : 2 ^ 8 ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hle
        norm_num at hpow
        exact_mod_cast hpow
      have hdouble := Lb_double ((2 ^ (n + 8) : ℕ) : ℝ) hge
      have hnext : 2 * ((2 ^ (n + 8) : ℕ) : ℝ) = ((2 ^ (n + 8 + 1) : ℕ) : ℝ) := by
        rw [pow_succ]
        push_cast
        ring
      calc
        (1 / 4 : ℝ) * ((2 ^ (n + 8 + 1) : ℕ) : ℝ)
            = (1 / 4 : ℝ) * (2 * ((2 ^ (n + 8) : ℕ) : ℝ)) := by rw [hnext]
        _ = 2 * ((1 / 4 : ℝ) * ((2 ^ (n + 8) : ℕ) : ℝ)) := by ring
        _ ≤ 2 * Lb ((2 ^ (n + 8) : ℕ) : ℝ) := by linarith [ih]
        _ ≤ Lb (2 * ((2 ^ (n + 8) : ℕ) : ℝ)) := hdouble
        _ = Lb ((2 ^ (n + 8 + 1) : ℕ) : ℝ) := by rw [hnext]

lemma theta_quarter_pow_aux (n : ℕ) :
    (1 / 4 : ℝ) * ((2 ^ (n + 8) : ℕ) : ℝ) ≤
      Chebyshev.theta (2 * ((2 ^ (n + 8) : ℕ) : ℝ)) := by
  exact le_trans (Lb_pow_aux n) (Lb_le_theta (2 ^ (n + 8)))

theorem theta_two_pow_ge_quarter_256 (Q : ℕ) (hQ : 256 ≤ Q) (hpow : ∃ k : ℕ, Q = 2 ^ k) :
    (1 / 4 : ℝ) * (Q : ℝ) ≤ Chebyshev.theta (2 * (Q : ℝ)) := by
  rcases hpow with ⟨k, rfl⟩
  have hk : 8 ≤ k := by
    by_contra hlt
    have hkle : k ≤ 7 := by omega
    have hpowle : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hkle
    norm_num at hpowle
    omega
  have hk' : k = (k - 8) + 8 := by omega
  rw [hk']
  exact theta_quarter_pow_aux (k - 8)


/-- Base consequence at `Q = 256`: `θ 512 >= 64`. -/
theorem theta_512_ge_64 : (64 : ℝ) ≤ Chebyshev.theta 512 := by
  have h := theta_two_pow_ge_quarter_256 256 (by norm_num) ⟨8, by norm_num⟩
  norm_num at h
  simpa using h

end Schedule

namespace Layer

/- ## 1. Capped scales and power-of-two existence -/

/-- A scale `G` is *capped* for integer limit `M` and pool maximum `dmax`
when it is positive, respects the cap, and is maximal up to a factor of two. -/
def IsCappedScale (G dmax M : ℕ) : Prop :=
  0 < G ∧ G * dmax ≤ M ∧ M < 2 * G * dmax

/-- For every integer cap limit `M >= dmax > 0`, some power of two is a
capped scale. -/
theorem exists_pow_two_cappedScale (M dmax : ℕ) (hd : 0 < dmax) (hM : dmax ≤ M) :
    ∃ g : ℕ, IsCappedScale (2 ^ g) dmax M := by
  let q := M / dmax
  have hq : 1 ≤ q := (Nat.one_le_div_iff hd).2 hM
  have hqne : q ≠ 0 := Nat.ne_of_gt hq
  refine ⟨Nat.log 2 q, ?_, ?_, ?_⟩
  · positivity
  · have h1 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 hqne
    calc
      2 ^ Nat.log 2 q * dmax ≤ q * dmax := Nat.mul_le_mul_right dmax h1
      _ = M / dmax * dmax := rfl
      _ ≤ M := Nat.div_mul_le_self M dmax
  · have h2 : q < 2 ^ (Nat.log 2 q).succ :=
      Nat.lt_pow_succ_log_self (by norm_num) q
    have hq1 : q + 1 ≤ 2 ^ (Nat.log 2 q + 1) := by
      simpa [Nat.succ_eq_add_one] using h2
    have hsplit : q * dmax + M % dmax = M := by
      simpa [q, Nat.mul_comm] using (Nat.div_add_mod M dmax)
    have hmodlt : M % dmax < dmax := Nat.mod_lt M hd
    have hMlt : M < (q + 1) * dmax := by
      calc
        M = q * dmax + M % dmax := hsplit.symm
        _ < q * dmax + dmax := Nat.add_lt_add_left hmodlt (q * dmax)
        _ = (q + 1) * dmax := by ring
    calc
      M < (q + 1) * dmax := hMlt
      _ ≤ 2 ^ (Nat.log 2 q + 1) * dmax := Nat.mul_le_mul_right dmax hq1
      _ = 2 * 2 ^ Nat.log 2 q * dmax := by
        rw [pow_succ]
        ring

/-- The same existence statement with a real-valued scale. -/
theorem exists_cappedScale_real (M dmax : ℕ) (hd : 0 < dmax) (hM : dmax ≤ M) :
    ∃ G : ℝ, 0 < G ∧ G * (dmax : ℝ) ≤ (M : ℝ) ∧
      (M : ℝ) < 2 * G * (dmax : ℝ) ∧ ∃ g : ℕ, G = (2 : ℝ) ^ g := by
  obtain ⟨g, hpos, hle, hgt⟩ := exists_pow_two_cappedScale M dmax hd hM
  refine ⟨(2 : ℝ) ^ g, by positivity, ?_, ?_, ⟨g, rfl⟩⟩
  · exact_mod_cast hle
  · have hgtR : (M : ℝ) < ((2 * 2 ^ g * dmax : ℕ) : ℝ) := by
      exact_mod_cast hgt
    push_cast at hgtR
    exact hgtR

/-- Specialization of the power-of-two existence lemma to the actual cap
limit `min (S * W / pA) S`. -/
theorem exists_pow_two_cappedScale_min (S W pA dmax : ℕ)
    (hd : 0 < dmax) (hM : dmax ≤ min ((S * W) / pA) S) :
    ∃ g : ℕ, IsCappedScale (2 ^ g) dmax (min ((S * W) / pA) S) :=
  exists_pow_two_cappedScale _ dmax hd hM

/- ## 2. Per-layer cost inversion -/

/-- Generic inversion: maximality `B' < 2 G dmax` gives
`R / (pA G) <= 2 R dmax / (pA B')`. -/
theorem layer_cost_le_of_half_lt
    {R pA dmax G B' : ℝ}
    (hR : 0 ≤ R) (hpA : 0 < pA) (hB' : 0 < B')
    (hd : 0 < dmax) (hmax : B' < 2 * G * dmax) :
    R / (pA * G) ≤ 2 * R * dmax / (pA * B') := by
  have hG : 0 < G := by nlinarith
  have h1 : 1 / G ≤ 2 * dmax / B' := by
    rw [div_le_div_iff₀ hG hB']
    nlinarith
  calc
    R / (pA * G) = (R / pA) * (1 / G) := by
      field_simp [hpA.ne', hG.ne']
    _ ≤ (R / pA) * (2 * dmax / B') :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hR hpA.le)
    _ = 2 * R * dmax / (pA * B') := by
      field_simp [hpA.ne', hB'.ne']

/- ## 3. Integer cap-limit and floor lemmas -/

/-- In the low region `pA <= W`, `min (S * W / pA) S = S`. -/
lemma min_mulSW_div_eq_left {S W pA : ℕ} (hpA : 0 < pA) (hpAW : pA ≤ W) :
    min ((S * W) / pA) S = S := by
  apply min_eq_right
  rw [Nat.le_div_iff_mul_le hpA]
  exact Nat.mul_le_mul_left S hpAW

/-- In the high region `W < pA`, `min (S * W / pA) S = S * W / pA`. -/
lemma min_mulSW_div_eq_right {S W pA : ℕ}
    (hS : 0 < S) (hpA : 0 < pA) (hpAW : W < pA) :
    min ((S * W) / pA) S = (S * W) / pA := by
  apply min_eq_left
  have hlt : (S * W) / pA < S := by
    rw [Nat.div_lt_iff_lt_mul hpA]
    exact mul_lt_mul_of_pos_left hpAW hS
  exact hlt.le

/-- Integer floor factor: for `pA <= N`, `N <= 2 * pA * (N / pA)`. -/
lemma le_two_mul_mul_div {N pA : ℕ} (hpA : 0 < pA) (hN : pA ≤ N) :
    N ≤ 2 * pA * (N / pA) := by
  let B := N / pA
  have hB : 1 ≤ B := (Nat.one_le_div_iff hpA).2 hN
  have hsplit : pA * B + N % pA = N := by
    simpa [B, Nat.mul_comm] using (Nat.div_add_mod N pA)
  have hmodlt : N % pA < pA := Nat.mod_lt N hpA
  have h1 : N < pA * (B + 1) := by
    calc
      N = pA * B + N % pA := hsplit.symm
      _ < pA * B + pA := Nat.add_lt_add_left hmodlt (pA * B)
      _ = pA * (B + 1) := by ring
  have h2 : B + 1 ≤ 2 * B := by omega
  have h3 : pA * (B + 1) ≤ pA * (2 * B) := Nat.mul_le_mul_left pA h2
  calc
    N ≤ pA * (2 * B) := le_of_lt (lt_of_lt_of_le h1 h3)
    _ = 2 * pA * (N / pA) := by
      simp only [B]
      ring

/-- Real floor factor specialized to `N = S * W`, `pA <= S`, `0 < W`. -/
lemma mulSW_le_two_mul_mul_div {S W pA : ℕ}
    (hW : 0 < W) (hpA : 0 < pA) (hpAS : pA ≤ S) :
    (S : ℝ) * (W : ℝ) ≤
      2 * (pA : ℝ) * (((S * W) / pA : ℕ) : ℝ) := by
  have hpASW : pA ≤ S * W := by
    calc
      pA ≤ S := hpAS
      _ = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * W := Nat.mul_le_mul_left S hW
  have h := le_two_mul_mul_div hpA hpASW
  have hcast : ((S * W : ℕ) : ℝ) ≤ ((2 * pA * ((S * W) / pA) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  exact hcast

/-- Low-level capped layer bound: if `pA <= W`, then
`R / (pA G) <= 2 R dmax / (pA S)`. -/
theorem layer_cost_low
    (R : ℝ) (S W pA dmax G : ℕ)
    (hR : 0 ≤ R) (hS : 0 < S) (hpA : 0 < pA) (hd : 0 < dmax)
    (hpAW : pA ≤ W)
    (hcap : IsCappedScale G dmax (min ((S * W) / pA) S)) :
    R / ((pA : ℝ) * (G : ℝ)) ≤
      2 * R * (dmax : ℝ) / ((pA : ℝ) * (S : ℝ)) := by
  have hmin := min_mulSW_div_eq_left (S := S) (W := W) (pA := pA) hpA hpAW
  have hscale : IsCappedScale G dmax S := by simpa [hmin] using hcap
  have hmaxR : (S : ℝ) < 2 * (G : ℝ) * (dmax : ℝ) := by
    exact_mod_cast hscale.2.2
  have h := layer_cost_le_of_half_lt (R := R) (pA := (pA : ℝ))
    (dmax := (dmax : ℝ)) (G := (G : ℝ)) (B' := (S : ℝ))
    hR (by exact_mod_cast hpA) (by exact_mod_cast hS)
    (by exact_mod_cast hd) hmaxR
  simpa using h

/-- High-level capped layer bound with the floor factor: if `W < pA <= S`
and `0 < W`, then `R / (pA G) <= 4 R dmax / (S W)`. -/
theorem layer_cost_high
    (R : ℝ) (S W pA dmax G : ℕ)
    (hR : 0 ≤ R) (hS : 0 < S) (hW : 0 < W) (hpA : 0 < pA) (hd : 0 < dmax)
    (hpAW : W < pA) (hpAS : pA ≤ S)
    (hcap : IsCappedScale G dmax (min ((S * W) / pA) S)) :
    R / ((pA : ℝ) * (G : ℝ)) ≤
      4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ)) := by
  have hmin := min_mulSW_div_eq_right (S := S) (W := W) (pA := pA) hS hpA hpAW
  have hscale : IsCappedScale G dmax ((S * W) / pA) := by simpa [hmin] using hcap
  have hpASW : pA ≤ S * W := by
    calc
      pA ≤ S := hpAS
      _ = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * W := Nat.mul_le_mul_left S hW
  have hBpos : 0 < (S * W) / pA := by
    have hB1 : 1 ≤ (S * W) / pA := (Nat.one_le_div_iff hpA).2 hpASW
    omega
  have hmaxR : (((S * W) / pA : ℕ) : ℝ) < 2 * (G : ℝ) * (dmax : ℝ) := by
    exact_mod_cast hscale.2.2
  have hlayer := layer_cost_le_of_half_lt (R := R) (pA := (pA : ℝ))
    (dmax := (dmax : ℝ)) (G := (G : ℝ))
    (B' := (((S * W) / pA : ℕ) : ℝ))
    hR (by exact_mod_cast hpA) (by exact_mod_cast hBpos)
    (by exact_mod_cast hd) hmaxR
  have hfloor := mulSW_le_two_mul_mul_div hW hpA hpAS
  have hden1 : (0 : ℝ) < (pA : ℝ) * (((S * W) / pA : ℕ) : ℝ) := by positivity
  have hden2 : (0 : ℝ) < (S : ℝ) * (W : ℝ) := by positivity
  have hstep :
      2 * R * (dmax : ℝ) / ((pA : ℝ) * (((S * W) / pA : ℕ) : ℝ)) ≤
        4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hcoef : (0 : ℝ) ≤ 2 * R * (dmax : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hfloor hcoef
    nlinarith
  exact hlayer.trans hstep

/- ## 4. Low and high layer sums -/

/-- Geometric sum `sum_{a=1}^{e} 1/p^a <= 1/(p-1)` for `p > 1`. -/
lemma sum_inv_pow_le_inv_sub_one (p : ℕ) (hp : 1 < p) (e : ℕ) :
    (∑ a ∈ Finset.range e, (1 : ℝ) / (p : ℝ) ^ (a + 1)) ≤
      1 / ((p : ℝ) - 1) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hden : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hterm : ∀ a : ℕ,
      (1 : ℝ) / (p : ℝ) ^ (a + 1) =
        (1 / ((p : ℝ) - 1)) *
          ((1 : ℝ) / (p : ℝ) ^ a - 1 / (p : ℝ) ^ (a + 1)) := by
    intro a
    have hpow : (p : ℝ) ^ (a + 1) ≠ 0 := by positivity
    have hpow0 : (p : ℝ) ^ a ≠ 0 := by positivity
    field_simp [hp0, hden.ne', hpow, hpow0]
    ring
  calc
    ∑ a ∈ Finset.range e, (1 : ℝ) / (p : ℝ) ^ (a + 1)
        = ∑ a ∈ Finset.range e,
            (1 / ((p : ℝ) - 1)) *
              ((1 : ℝ) / (p : ℝ) ^ a - 1 / (p : ℝ) ^ (a + 1)) := by
          exact Finset.sum_congr rfl (fun a _ => hterm a)
    _ = (1 / ((p : ℝ) - 1)) *
          ∑ a ∈ Finset.range e,
            ((1 : ℝ) / (p : ℝ) ^ a - 1 / (p : ℝ) ^ (a + 1)) := by
          rw [Finset.mul_sum]
    _ = (1 / ((p : ℝ) - 1)) *
          ((1 : ℝ) / (p : ℝ) ^ 0 - 1 / (p : ℝ) ^ e) := by
          congr 1
          exact Finset.sum_range_sub' (fun a => (1 : ℝ) / (p : ℝ) ^ a) e
    _ ≤ 1 / ((p : ℝ) - 1) := by
          have hcoef : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
          have hdiff : (1 : ℝ) / (p : ℝ) ^ 0 - 1 / (p : ℝ) ^ e ≤ 1 := by
            have hpos : 0 ≤ 1 / (p : ℝ) ^ e := by positivity
            simp only [pow_zero, div_one]
            linarith
          calc
            (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / (p : ℝ) ^ 0 - 1 / (p : ℝ) ^ e)
                ≤ (1 / ((p : ℝ) - 1)) * 1 :=
                  mul_le_mul_of_nonneg_left hdiff hcoef
            _ = 1 / ((p : ℝ) - 1) := by ring

/-- Subset version of the geometric bound. -/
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

/-- Low-layer sum: each low layer costs at most
`2 R dmax / (p^(a+1) S)`; summing over any subset of `range e` gives
`2 R dmax / (S (p - 1))`. -/
theorem low_layers_sum_le
    (p e S dmax : ℕ) (R : ℝ)
    (hp : 1 < p) (hS : 0 < S) (hR : 0 ≤ R)
    (cost : ℕ → ℝ) (L : Finset ℕ) (hL : L ⊆ Finset.range e)
    (hcost : ∀ a ∈ L,
      cost a ≤ 2 * R * (dmax : ℝ) / ((p : ℝ) ^ (a + 1) * (S : ℝ))) :
    (∑ a ∈ L, cost a) ≤
      2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsum : (∑ a ∈ L, cost a) ≤
      ∑ a ∈ L, 2 * R * (dmax : ℝ) / ((p : ℝ) ^ (a + 1) * (S : ℝ)) :=
    Finset.sum_le_sum hcost
  have hfactor :
      (∑ a ∈ L, 2 * R * (dmax : ℝ) / ((p : ℝ) ^ (a + 1) * (S : ℝ))) =
        (2 * R * (dmax : ℝ) / (S : ℝ)) *
          ∑ a ∈ L, (1 : ℝ) / (p : ℝ) ^ (a + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := by positivity
    field_simp [hpw, hS.ne', hp0]
  have hgeom := sum_inv_pow_le_inv_sub_one_of_subset p hp hL
  have hC : (0 : ℝ) ≤ 2 * R * (dmax : ℝ) / (S : ℝ) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hgeom hC
  calc
    (∑ a ∈ L, cost a)
        ≤ (2 * R * (dmax : ℝ) / (S : ℝ)) *
            ∑ a ∈ L, (1 : ℝ) / (p : ℝ) ^ (a + 1) := by
          rw [← hfactor]
          exact hsum
    _ ≤ (2 * R * (dmax : ℝ) / (S : ℝ)) * (1 / ((p : ℝ) - 1)) := hprod
    _ = 2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [hS.ne', hden.ne']

/-- High-layer sum: each high layer costs at most `4 R dmax / (S W)`,
so a finite set `H` of high levels contributes at most
`|H| * 4 R dmax / (S W)`. -/
theorem high_layers_sum_le
    (S W dmax : ℕ) (R : ℝ) (cost : ℕ → ℝ) (H : Finset ℕ)
    (hcost : ∀ a ∈ H,
      cost a ≤ 4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) :
    (∑ a ∈ H, cost a) ≤
      (H.card : ℝ) * (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
  have hsum : (∑ a ∈ H, cost a) ≤
      ∑ _a ∈ H, (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) :=
    Finset.sum_le_sum hcost
  calc
    (∑ a ∈ H, cost a)
        ≤ ∑ _a ∈ H, (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := hsum
    _ = (H.card : ℝ) * (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/- ## 5. Assembly theorems -/

/-- Assembled capped total-cost bound for one prime `p` over `e` levels:
low levels contribute the geometric sum, high levels contribute the floor
bound times the number of high levels. -/
theorem capped_prime_cost_le
    (p e S W dmax : ℕ) (R : ℝ) (G : ℕ → ℕ)
    (hp : 1 < p) (hS : 0 < S) (hW : 0 < W) (hd : 0 < dmax) (hR : 0 ≤ R)
    (hlevels : ∀ a ∈ Finset.range e, p ^ (a + 1) ≤ S)
    (hcap : ∀ a ∈ Finset.range e,
      IsCappedScale (G a) dmax (min ((S * W) / p ^ (a + 1)) S)) :
    (∑ a ∈ Finset.range e,
        R / (((p : ℝ) ^ (a + 1)) * (G a : ℝ))) ≤
      2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
        (((Finset.range e).filter (fun a => W < p ^ (a + 1))).card : ℝ) *
          (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
  let low := (Finset.range e).filter (fun a => p ^ (a + 1) ≤ W)
  let high := (Finset.range e).filter (fun a => W < p ^ (a + 1))
  let cost : ℕ → ℝ := fun a => R / (((p : ℝ) ^ (a + 1)) * (G a : ℝ))
  have hpart : (∑ a ∈ Finset.range e, cost a) =
      (∑ a ∈ low, cost a) + (∑ a ∈ high, cost a) := by
    have hnot : (Finset.range e).filter (fun a => ¬ p ^ (a + 1) ≤ W) = high := by
      ext a
      simp [high]
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range e)
      (fun a => p ^ (a + 1) ≤ W) cost
    rw [hnot] at h
    exact h.symm
  have hlow : (∑ a ∈ low, cost a) ≤
      2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
    apply low_layers_sum_le p e S dmax R hp hS hR cost low
      (Finset.filter_subset _ _)
    intro a ha
    have hmem := Finset.mem_filter.mp ha
    have hpaW : p ^ (a + 1) ≤ W := hmem.2
    have hcap_a := hcap a hmem.1
    have hlayer := layer_cost_low R S W (p ^ (a + 1)) dmax (G a)
      hR hS (by positivity) hd hpaW hcap_a
    simpa [cost, Nat.cast_pow] using hlayer
  have hhigh : (∑ a ∈ high, cost a) ≤
      (high.card : ℝ) * (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
    apply high_layers_sum_le S W dmax R cost high
    intro a ha
    have hmem := Finset.mem_filter.mp ha
    have hpaS : p ^ (a + 1) ≤ S := hlevels a hmem.1
    have hWpa : W < p ^ (a + 1) := hmem.2
    have hcap_a := hcap a hmem.1
    have hlayer := layer_cost_high R S W (p ^ (a + 1)) dmax (G a)
      hR hS hW (by positivity) hd hWpa hpaS hcap_a
    simpa [cost, Nat.cast_pow] using hlayer
  calc
    (∑ a ∈ Finset.range e,
        R / (((p : ℝ) ^ (a + 1)) * (G a : ℝ)))
        = (∑ a ∈ low, cost a) + (∑ a ∈ high, cost a) := hpart
    _ ≤ 2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
          (high.card : ℝ) * (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) :=
        add_le_add hlow hhigh
    _ = 2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
          (((Finset.range e).filter (fun a => W < p ^ (a + 1))).card : ℝ) *
            (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
        rfl

/-- Coarser form of the single-prime bound with the high-level count
replaced by the total number of levels `e`. -/
theorem capped_prime_cost_le_range
    (p e S W dmax : ℕ) (R : ℝ) (G : ℕ → ℕ)
    (hp : 1 < p) (hS : 0 < S) (hW : 0 < W) (hd : 0 < dmax) (hR : 0 ≤ R)
    (hlevels : ∀ a ∈ Finset.range e, p ^ (a + 1) ≤ S)
    (hcap : ∀ a ∈ Finset.range e,
      IsCappedScale (G a) dmax (min ((S * W) / p ^ (a + 1)) S)) :
    (∑ a ∈ Finset.range e,
        R / (((p : ℝ) ^ (a + 1)) * (G a : ℝ))) ≤
      2 * R * (dmax : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
        (e : ℝ) * (4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ))) := by
  have h := capped_prime_cost_le p e S W dmax R G hp hS hW hd hR hlevels hcap
  refine h.trans ?_
  have hcardNat :
      ((Finset.range e).filter (fun a => W < p ^ (a + 1))).card ≤ e := by
    simpa using Finset.card_filter_le (Finset.range e)
      (fun a => W < p ^ (a + 1))
  have hcard :
      ((((Finset.range e).filter (fun a => W < p ^ (a + 1))).card : ℕ) : ℝ) ≤
        (e : ℝ) := by
    exact_mod_cast hcardNat
  have hC : (0 : ℝ) ≤ 4 * R * (dmax : ℝ) / ((S : ℝ) * (W : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hcard hC
  linarith

/-- Assembled capped total-cost bound summed over any finite set `P` of
primes, with per-prime reciprocal pool cost `R p`, pool maximum `dmax p`,
level count `e p` and scale sequence `G p a`. -/
theorem capped_total_cost_le
    (P : Finset ℕ) (e : ℕ → ℕ) (R : ℕ → ℝ) (dmax : ℕ → ℕ)
    (G : ℕ → ℕ → ℕ) (S W : ℕ)
    (hp : ∀ p ∈ P, 1 < p) (hS : 0 < S) (hW : 0 < W)
    (hd : ∀ p ∈ P, 0 < dmax p) (hR : ∀ p ∈ P, 0 ≤ R p)
    (hlevels : ∀ p ∈ P, ∀ a ∈ Finset.range (e p), p ^ (a + 1) ≤ S)
    (hcap : ∀ p ∈ P, ∀ a ∈ Finset.range (e p),
      IsCappedScale (G p a) (dmax p) (min ((S * W) / p ^ (a + 1)) S)) :
    (∑ p ∈ P, ∑ a ∈ Finset.range (e p),
        R p / (((p : ℝ) ^ (a + 1)) * (G p a : ℝ))) ≤
      ∑ p ∈ P,
        (2 * R p * (dmax p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
          (((Finset.range (e p)).filter (fun a => W < p ^ (a + 1))).card : ℝ) *
            (4 * R p * (dmax p : ℝ) / ((S : ℝ) * (W : ℝ)))) := by
  apply Finset.sum_le_sum
  intro p hpP
  exact capped_prime_cost_le p (e p) S W (dmax p) (R p) (G p)
    (hp p hpP) hS hW (hd p hpP) (hR p hpP) (hlevels p hpP) (hcap p hpP)

end Layer

/-! ## Lane B oracle interface and concrete cost function -/

/-- Lane B `PoolOracle`, copied verbatim from `Erdos311AssemblyGlobal`. -/
def PoolOracle (S N : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ (p a : ℕ), p.Prime → 1 ≤ a → a ≤ p.log S → ∀ r : ZMod p,
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ N) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ c p a

noncomputable def primeCost (S : ℕ) (c : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (p.log S), (1 : ℝ) / (p : ℝ) ^ a * c p a

noncomputable def totalCost (S : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE S, primeCost S c p

/-- Concrete cost function used by the direct oracle. -/
noncomputable def cost (S : ℕ) : ℕ → ℕ → ℝ :=
  fun p a =>
    if p = 2 then 1
    else if p < W S then
      if p ^ a ≤ W S then 4 * (p : ℝ) / (S : ℝ)
      else 8 * (p : ℝ) * ((p : ℝ) ^ a) / ((S : ℝ) * (W S : ℝ))
    else 16 * ((p : ℝ) ^ a) / (S : ℝ)

@[simp] lemma cost_two (S a : ℕ) : cost S 2 a = 1 := by simp [cost]

@[simp] lemma cost_odd_low {S p a : ℕ} (hp2 : p ≠ 2) (hpW : p < W S)
    (hpa : p ^ a ≤ W S) : cost S p a = 4 * (p : ℝ) / (S : ℝ) := by
  simp [cost, hp2, hpW, hpa]

@[simp] lemma cost_odd_high {S p a : ℕ} (hp2 : p ≠ 2) (hpW : p < W S)
    (hpa : ¬ p ^ a ≤ W S) :
    cost S p a = 8 * (p : ℝ) * ((p : ℝ) ^ a) / ((S : ℝ) * (W S : ℝ)) := by
  simp [cost, hp2, hpW, hpa]

@[simp] lemma cost_structured {S p a : ℕ} (hp2 : p ≠ 2) (hpW : ¬ p < W S) :
    cost S p a = 16 * ((p : ℝ) ^ a) / (S : ℝ) := by
  simp [cost, hp2, hpW]

lemma W_eq_sched (S : ℕ) : W S = Schedule.W (Real.log (S : ℝ)) := by
  simp [W, Schedule.W, pow_two]


/-! ## Direct oracle helper lemmas -/

lemma log_ge_1000 {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    1000 ≤ Real.log (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have h := Real.log_le_log (Real.exp_pos 1000) hS
  simpa using h

lemma W_pos_of_exp {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) : 0 < W S := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hb : 10 ^ 9 ≤ Schedule.W L := Schedule.W_ge_billion L hL
  have hWeq : W S = Schedule.W L := by simpa [L] using W_eq_sched S
  rw [hWeq]
  omega

lemma W_le_S_of_exp {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) : W S ≤ S := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hWLsq : (W S : ℝ) * L ^ 2 ≤ (S : ℝ) := by
    have h := Schedule.W_mul_L_sq_le_exp L hL
    have hWeq : Schedule.W L = W S := by simpa [L] using (W_eq_sched S).symm
    rw [hWeq, Real.exp_log hSposR] at h
    exact h
  have hLsq1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hWnonneg : (0 : ℝ) ≤ (W S : ℝ) := by positivity
  have hcast : (W S : ℝ) ≤ (S : ℝ) := by
    calc
      (W S : ℝ) = (W S : ℝ) * 1 := by ring
      _ ≤ (W S : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left hLsq1 hWnonneg
      _ ≤ (S : ℝ) := hWLsq
  exact_mod_cast hcast

lemma min_mulSW_div_eq_of_le {S W' pA : ℕ}
    (hS : 0 < S) (hpA : 0 < pA) (hWpA : W' ≤ pA) :
    min ((S * W') / pA) S = (S * W') / pA := by
  apply min_eq_left
  have hle : S * W' ≤ S * pA := Nat.mul_le_mul_left S hWpA
  calc
    (S * W') / pA ≤ (S * pA) / pA := Nat.div_le_div_right hle
    _ = S := Nat.mul_div_cancel S hpA

lemma two_div_G_le_low {S p G dmax : ℕ} (hG : 0 < G) (hS : 0 < S)
    (hmax : S < 2 * G * dmax) (hdmaxp : dmax ≤ p) :
    (2 : ℝ) / (G : ℝ) ≤ 4 * (p : ℝ) / (S : ℝ) := by
  have hGp : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hSp : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hmaxR : (S : ℝ) < 2 * (G : ℝ) * (dmax : ℝ) := by exact_mod_cast hmax
  have hdR : (dmax : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdmaxp
  have hinv : (1 : ℝ) / (G : ℝ) ≤ 2 * (dmax : ℝ) / (S : ℝ) := by
    rw [div_le_div_iff₀ hGp hSp]
    nlinarith
  calc
    (2 : ℝ) / (G : ℝ) = 2 * ((1 : ℝ) / (G : ℝ)) := by ring
    _ ≤ 2 * (2 * (dmax : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = 4 * (dmax : ℝ) / (S : ℝ) := by ring
    _ ≤ 4 * (p : ℝ) / (S : ℝ) := by
        have hc : (0 : ℝ) ≤ 4 / (S : ℝ) := by positivity
        calc
          4 * (dmax : ℝ) / (S : ℝ) = (4 / (S : ℝ)) * (dmax : ℝ) := by ring
          _ ≤ (4 / (S : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_left hdR hc
          _ = 4 * (p : ℝ) / (S : ℝ) := by ring

lemma two_div_G_le_high {S pA dmax G p : ℕ}
    (hS : 0 < S) (hW : 0 < W S) (hpA : 0 < pA) (hd : 0 < dmax)
    (hpAW : W S < pA) (hpAS : pA ≤ S)
    (hcap : Layer.IsCappedScale G dmax (min ((S * W S) / pA) S))
    (hdmaxp : dmax ≤ p) :
    (2 : ℝ) / (G : ℝ) ≤ 8 * (p : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
  have hh := Layer.layer_cost_high (R := 2) S (W S) pA dmax G
    (by norm_num) hS hW hpA hd hpAW hpAS hcap
  have hA : (0 : ℝ) ≤ (pA : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hh hA
  have hL : (pA : ℝ) * (2 / ((pA : ℝ) * (G : ℝ))) = (2 : ℝ) / (G : ℝ) := by
    have hAne : (pA : ℝ) ≠ 0 := by positivity
    have hGpos : 0 < G := hcap.1
    have hGne : (G : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hGpos)
    field_simp [hAne, hGne]
  have hR : (pA : ℝ) *
      (4 * 2 * (dmax : ℝ) / ((S : ℝ) * (W S : ℝ))) =
      8 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by ring
  have hstep : 8 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) ≤
      8 * (p : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
    have hc : (0 : ℝ) ≤ 8 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by positivity
    have hdR : (dmax : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdmaxp
    calc
      8 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) =
          (8 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) * (dmax : ℝ) := by ring
      _ ≤ (8 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left hdR hc
      _ = 8 * (p : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by ring
  calc
    (2 : ℝ) / (G : ℝ)
        = (pA : ℝ) * (2 / ((pA : ℝ) * (G : ℝ))) := hL.symm
    _ ≤ (pA : ℝ) *
        (4 * 2 * (dmax : ℝ) / ((S : ℝ) * (W S : ℝ))) := hmul
    _ = 8 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := hR
    _ ≤ 8 * (p : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := hstep

lemma four_div_G_le_structured {S pA dmax G : ℕ}
    (hS : 0 < S) (hW : 0 < W S) (hpA : 0 < pA) (hWpA : W S ≤ pA)
    (hpAS : pA ≤ S) (hG : 0 < G) (hcap : Layer.IsCappedScale G dmax (min ((S * W S) / pA) S))
    (hdmaxW : dmax ≤ W S) :
    (4 : ℝ) / (G : ℝ) ≤ 16 * (pA : ℝ) / (S : ℝ) := by
  let q := (S * W S) / pA
  have hmin : min ((S * W S) / pA) S = q :=
    min_mulSW_div_eq_of_le hS hpA hWpA
  have hscale : Layer.IsCappedScale G dmax q := by simpa [q, hmin] using hcap
  have hq_pos : 0 < q := by
    have hWq : W S ≤ q := by
      rw [show q = (S * W S) / pA from rfl, Nat.le_div_iff_mul_le hpA]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right (W S) hpAS
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hmaxR : (q : ℝ) < 2 * (G : ℝ) * (dmax : ℝ) := by exact_mod_cast hscale.2.2
  have hGp : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hfloor := Layer.mulSW_le_two_mul_mul_div (S := S) (W := W S) (pA := pA)
    hW hpA hpAS
  have h1G : (1 : ℝ) / (G : ℝ) ≤
      4 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
    have hfirst : (1 : ℝ) / (G : ℝ) ≤ 2 * (dmax : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hGp hqR]
      nlinarith
    have hqinv : (1 : ℝ) / (q : ℝ) ≤
        2 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
      have hden : (0 : ℝ) < (S : ℝ) * (W S : ℝ) := by positivity
      rw [div_le_div_iff₀ hqR hden]
      nlinarith
    have hsecond : 2 * (dmax : ℝ) / (q : ℝ) ≤
        4 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
      calc
        2 * (dmax : ℝ) / (q : ℝ) = (2 * (dmax : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by ring
        _ ≤ (2 * (dmax : ℝ)) *
            (2 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) :=
            mul_le_mul_of_nonneg_left hqinv (by positivity)
        _ = 4 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by ring
    exact hfirst.trans hsecond
  have hdR : (dmax : ℝ) ≤ (W S : ℝ) := by exact_mod_cast hdmaxW
  calc
    (4 : ℝ) / (G : ℝ) = 4 * ((1 : ℝ) / (G : ℝ)) := by ring
    _ ≤ 4 * (4 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) :=
        mul_le_mul_of_nonneg_left h1G (by norm_num)
    _ = 16 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by ring
    _ ≤ 16 * (W S : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
        have hc : (0 : ℝ) ≤ 16 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by positivity
        calc
          16 * (dmax : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) =
              (16 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) * (dmax : ℝ) := by ring
          _ ≤ (16 * (pA : ℝ) / ((S : ℝ) * (W S : ℝ))) * (W S : ℝ) :=
              mul_le_mul_of_nonneg_left hdR hc
          _ = 16 * (W S : ℝ) * (pA : ℝ) / ((S : ℝ) * (W S : ℝ)) := by ring
    _ = 16 * (pA : ℝ) / (S : ℝ) := by
        have hSne : (S : ℝ) ≠ 0 := by positivity
        have hWne : (W S : ℝ) ≠ 0 := by positivity
        field_simp [hSne, hWne]

lemma prime_two_mul_not_prime (Q : ℕ) (hQ : 2 ≤ Q) : ¬ Nat.Prime (2 * Q) := by
  intro hp
  have hdvd : 2 ∣ 2 * Q := dvd_mul_right 2 Q
  have heq := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hdvd
  omega

lemma structured_product_ge {S Q p : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ))
    (hQ256 : 256 ≤ Q) (hQpow : ∃ k : ℕ, Q = 2 ^ k)
    (hQ8 : 8 * Real.log (S : ℝ) ≤ (Q : ℝ)) (hpS : p ≤ S) :
    (p : ℝ) ≤
      ∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ) := by
  let L := Real.log (S : ℝ)
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hQposNat : 0 < Q := by omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQposNat
  let Rset : Finset ℕ := (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime
  let P : ℝ := ∏ q ∈ Rset, (q : ℝ)
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro q hq
    have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
    have hqpos : 0 < q := hqp.pos
    exact_mod_cast hqpos
  have hPne : ∀ q ∈ Rset, (q : ℝ) ≠ 0 := by
    intro q hq
    have hqp : Nat.Prime q := (Finset.mem_filter.mp hq).2
    exact_mod_cast hqp.ne_zero
  have hRset : Rset = Nat.primesLE (2 * Q - 1) := by
    simpa [Rset] using (Nat.primesLE_eq_filter_Icc_one (2 * Q - 1)).symm
  have hlogP : Real.log P = Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ)) := by
    calc
      Real.log P = ∑ q ∈ Rset, Real.log (q : ℝ) := Real.log_prod hPne
      _ = ∑ q ∈ Nat.primesLE (2 * Q - 1), Real.log (q : ℝ) := by rw [hRset]
      _ = Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ)) :=
          (Chebyshev.theta_eq_sum_primesLE_log (2 * Q - 1)).symm
  have hnotPrime : ¬ Nat.Prime (2 * Q) :=
    prime_two_mul_not_prime Q (by omega)
  have hsetTheta : Nat.primesLE (2 * Q) = Nat.primesLE (2 * Q - 1) := by
    ext q
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hqle, hqprime⟩
      have hqne : q ≠ 2 * Q := by
        rintro rfl
        exact hnotPrime hqprime
      have hqlt : q < 2 * Q := lt_of_le_of_ne hqle hqne
      exact ⟨by omega, hqprime⟩
    · rintro ⟨hqle, hqprime⟩
      exact ⟨le_trans hqle (Nat.sub_le (2 * Q) 1), hqprime⟩
  have htheta_eq : Chebyshev.theta (2 * (Q : ℝ)) =
      Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ)) := by
    have hcast2 : 2 * (Q : ℝ) = ((2 * Q : ℕ) : ℝ) := by push_cast; ring
    rw [hcast2, Chebyshev.theta_eq_sum_primesLE_log (2 * Q),
      Chebyshev.theta_eq_sum_primesLE_log (2 * Q - 1), hsetTheta]
  have htheta_ge : L ≤ Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ)) := by
    rw [← htheta_eq]
    have h := Schedule.theta_two_pow_ge_quarter_256 Q hQ256 hQpow
    linarith
  have hP_eq_exp : P = Real.exp (Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ))) := by
    rw [← hlogP]
    exact (Real.exp_log hPpos).symm
  have hP_ge_S : (S : ℝ) ≤ P := by
    calc
      (S : ℝ) = Real.exp L := (Real.exp_log hSposR).symm
      _ ≤ Real.exp (Chebyshev.theta (((2 * Q - 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr htheta_ge
      _ = P := hP_eq_exp.symm
  have hpR : (p : ℝ) ≤ (S : ℝ) := by exact_mod_cast hpS
  calc
    (p : ℝ) ≤ (S : ℝ) := hpR
    _ ≤ P := hP_ge_S

lemma scaled_pool_witness
    {S p a M G dmax R : ℕ} {D : Finset ℕ} {r : ZMod p}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (hGpow : ∃ g : ℕ, G = 2 ^ g)
    (hcap : Layer.IsCappedScale G dmax M)
    (hMleS : M ≤ S) (hMdiv : M ≤ (S * W S) / p ^ a)
    (hDpos : ∀ d ∈ D, 1 ≤ d) (hDled : ∀ d ∈ D, d ≤ dmax)
    (hDfac : ∀ d ∈ D, d < p)
    (hDinv : (∑ d ∈ D, ((d : ZMod p)⁻¹)) = r * (G : ZMod p))
    (hDcost : (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ (R : ℝ)) :
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ S * W S) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) / (G : ℝ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpApos : 0 < p ^ a := pow_pos hp.pos a
  rcases hGpow with ⟨g, hG_eq⟩
  subst G
  have hGpos : 0 < 2 ^ g := pow_pos (by norm_num) g
  let K : Finset ℕ := D.image (fun d : ℕ => 2 ^ g * d)
  have hinj : Set.InjOn (fun d : ℕ => 2 ^ g * d) (D : Set ℕ) := by
    intro x hx y hy hxy
    exact Nat.eq_of_mul_eq_mul_left hGpos hxy
  have hGz : ((2 ^ g : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 ^ g := (ZMod.natCast_eq_zero_iff (2 ^ g) p).mp hzero
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hdvd2
    omega
  have hDz : ∀ d ∈ D, ((d : ZMod p) ≠ 0) := by
    intro d hd hzero
    rw [ZMod.natCast_eq_zero_iff d p] at hzero
    have hdpos : 0 < d := by have := hDpos d hd; omega
    have hle := Nat.le_of_dvd hdpos hzero
    have hlt := hDfac d hd
    omega
  have hprops : ∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
      (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ S * W S := by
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
    have hpa_le : p ^ a * (2 ^ g * d) ≤ S * W S := by
      calc
        p ^ a * (2 ^ g * d) = (2 ^ g * d) * p ^ a := Nat.mul_comm _ _
        _ ≤ S * W S := hpa_mul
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
    change (∑ k ∈ D.image (fun d : ℕ => 2 ^ g * d),
      ((k : ZMod p)⁻¹)) = r
    rw [Finset.sum_image hinj]
    calc
      (∑ d ∈ D, ((((2 ^ g * d : ℕ)) : ZMod p)⁻¹))
          = ∑ d ∈ D, (((2 ^ g : ℕ) : ZMod p)⁻¹ * ((d : ZMod p)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Nat.cast_mul, mul_inv]
      _ = ∑ d ∈ D, ((d : ZMod p)⁻¹ * (((2 ^ g : ℕ) : ZMod p)⁻¹)) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [mul_comm]
      _ = (∑ d ∈ D, ((d : ZMod p)⁻¹)) * (((2 ^ g : ℕ) : ZMod p)⁻¹) := by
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
    change (∑ k ∈ D.image (fun d : ℕ => 2 ^ g * d),
      (1 : ℝ) / (k : ℝ)) ≤ (R : ℝ) / (2 : ℝ) ^ g
    rw [Finset.sum_image hinj]
    have hterm : ∀ d ∈ D,
        (1 : ℝ) / (((2 ^ g * d : ℕ) : ℝ)) =
          (1 / (2 : ℝ) ^ g) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      rw [Nat.cast_mul, h2gR]
      have hdRpos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 0 < d by have := hDpos d hd; omega)
      have h2gpos : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
      field_simp [ne_of_gt h2gpos, ne_of_gt hdRpos]
    calc
      (∑ d ∈ D, (1 : ℝ) / (((2 ^ g * d : ℕ) : ℝ)))
          = ∑ d ∈ D, (1 / (2 : ℝ) ^ g) * ((1 : ℝ) / (d : ℝ)) :=
              Finset.sum_congr rfl hterm
      _ = (1 / (2 : ℝ) ^ g) * (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
              rw [Finset.mul_sum]
      _ ≤ (1 / (2 : ℝ) ^ g) * (R : ℝ) := by
              apply mul_le_mul_of_nonneg_left hDcost
              positivity
      _ = (R : ℝ) / (2 : ℝ) ^ g := by field_simp
  exact ⟨K, by simpa [K] using hprops, hinv, hcost⟩

theorem poolOracle_of_hStruct
    (hStruct : ∀ (Q p : ℕ) (r : ZMod p),
      256 ≤ Q → (∃ k, Q = 2 ^ k) → p.Prime → 3 ≤ p → Q * (2 * Q - 1) < p →
      (p : ℝ) ≤
        (∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ)) →
      ∃ D : Finset ℕ,
        (∀ d ∈ D, 1 ≤ d ∧ d ≤ Q * (2 * Q - 1)) ∧
        (∑ d ∈ D, ((d : ZMod p)⁻¹)) = r ∧
        (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ 4)
    {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    PoolOracle S (S * W S) (cost S) := by
  intro p a hp ha1 ha2 r
  have hSposR : (0 : ℝ) < (S : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := by exact_mod_cast hSposR
  have hWpos : 0 < W S := W_pos_of_exp hS
  have hW_le_S : W S ≤ S := W_le_S_of_exp hS
  have hL : 1000 ≤ Real.log (S : ℝ) := log_ge_1000 hS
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
      · simp [cost_two]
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
        have hW1 : 1 ≤ W S := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hWpos)
        refine ⟨le_rfl, by omega, ?_, ?_⟩
        · intro q hq hqdiv
          have hqle := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 1) hqdiv
          have hqgt : 1 < q := hq.one_lt
          omega
        · calc
            2 ^ a * 1 = 2 ^ a := Nat.mul_one _
            _ ≤ S := hp2S
            _ = S * 1 := (Nat.mul_one S).symm
            _ ≤ S * W S := Nat.mul_le_mul_left S hW1
      · rw [Finset.sum_singleton]
        simp [hr]
      · simp [cost_two]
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
    by_cases hpW : p < W S
    · let dmax : ℕ := pow2Q p
      have hdmax_pos : 0 < dmax := pow2Q_pos p
      have hdmax_lt_p : dmax < p := pow2Q_lt_self hp hp3
      have hdmax_le_p : dmax ≤ p := le_of_lt hdmax_lt_p
      have hdmax_le_S : dmax ≤ S := le_trans hdmax_le_p hpS
      have hdmax_le_M : dmax ≤ min ((S * W S) / p ^ a) S := by
        apply le_min
        · rw [Nat.le_div_iff_mul_le hpApos]
          calc
            dmax * p ^ a ≤ W S * p ^ a :=
              Nat.mul_le_mul_right (p ^ a) (by omega : dmax ≤ W S)
            _ ≤ W S * S := Nat.mul_le_mul_left (W S) hpA_le_S
            _ = S * W S := Nat.mul_comm _ _
        · exact hdmax_le_S
      obtain ⟨g, hcap⟩ := Layer.exists_pow_two_cappedScale
        (min ((S * W S) / p ^ a) S) dmax hdmax_pos hdmax_le_M
      let G : ℕ := 2 ^ g
      have hGpow : ∃ k : ℕ, G = 2 ^ k := ⟨g, rfl⟩
      have hGpos : 0 < G := hcap.1
      let rG : ZMod p := r * (G : ZMod p)
      obtain ⟨D, hDmem, hDinvD, hDcostD⟩ := pow2_pool_covers p hp hp3 rG
      have hDpos : ∀ d ∈ D, 1 ≤ d := by
        intro d hd
        have hmem := hDmem d hd
        rw [mem_pow2Pool] at hmem
        obtain ⟨b, hb, rfl⟩ := hmem
        have hpowpos : 0 < 2 ^ b := pow_pos (by norm_num) b
        omega
      have hDled : ∀ d ∈ D, d ≤ dmax := by
        intro d hd
        have hdvd := pow2Q_dvd_pool (hDmem d hd)
        exact Nat.le_of_dvd hdmax_pos hdvd
      have hDfac : ∀ d ∈ D, d < p := by
        intro d hd
        exact lt_of_le_of_lt (hDled d hd) hdmax_lt_p
      obtain ⟨K, hKprops, hKinv, hKcost⟩ := scaled_pool_witness
        (S := S) (p := p) (a := a) (M := min ((S * W S) / p ^ a) S)
        (G := G) (dmax := dmax) (R := 2) (D := D) (r := r)
        hp hp3 hGpow hcap (min_le_right _ _) (min_le_left _ _)
        hDpos hDled hDfac hDinvD hDcostD
      refine ⟨K, hKprops, hKinv, ?_⟩
      by_cases hpaW : p ^ a ≤ W S
      · rw [cost_odd_low hp2 hpW hpaW]
        have hmin : min ((S * W S) / p ^ a) S = S :=
          Layer.min_mulSW_div_eq_left (S := S) (W := W S) (pA := p ^ a) hpApos hpaW
        have hscale : Layer.IsCappedScale G dmax S := by simpa [hmin] using hcap
        have hcomp := two_div_G_le_low hGpos hSpos hscale.2.2 hdmax_le_p
        exact hKcost.trans hcomp
      · rw [cost_odd_high hp2 hpW hpaW]
        have hWlt : W S < p ^ a := Nat.lt_of_not_ge hpaW
        have hcomp := two_div_G_le_high (S := S) (pA := p ^ a) (dmax := dmax)
          (G := G) (p := p) hSpos hWpos hpApos hdmax_pos hWlt hpA_le_S hcap hdmax_le_p
        have hcast : ((p ^ a : ℕ) : ℝ) = (p : ℝ) ^ a := by rw [Nat.cast_pow]
        simpa [hcast] using hKcost.trans hcomp
    · -- structured branch
      let L : ℝ := Real.log (S : ℝ)
      have hL1000 : 1000 ≤ L := hL
      obtain ⟨k, hQ256n, hQ8n, hQ16n⟩ :=
        Schedule.pow2_schedule_exists L (by linarith)
      let Q : ℕ := 2 ^ k
      have hQ256 : 256 ≤ Q := hQ256n
      have hQ8 : 8 * L ≤ (Q : ℝ) := hQ8n
      have hQ16 : (Q : ℝ) < 16 * L := hQ16n
      have hQpow : ∃ j : ℕ, Q = 2 ^ j := ⟨k, rfl⟩
      let dmaxStr : ℕ := Q * (2 * Q - 1)
      have hdmax_pos : 0 < dmaxStr := by
        dsimp [dmaxStr]
        exact Nat.mul_pos (by omega : 0 < Q) (by omega : 0 < 2 * Q - 1)
      have h2Q1cast : ((2 * Q - 1 : ℕ) : ℝ) = 2 * (Q : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * Q := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
      have hdmaxR : (dmaxStr : ℝ) = (Q : ℝ) * (2 * (Q : ℝ) - 1) := by
        dsimp [dmaxStr]
        rw [Nat.cast_mul, h2Q1cast]
      have h512 := Schedule.dmax_lt_512_sq Q L (by linarith) hQ8 hQ16
      have hWlower : 512 * L ^ 2 ≤ (W S : ℝ) := by
        have hsub := (Nat.sub_one_lt_floor (a := 1000 * L ^ 2)).le
        have hWeq : ((Nat.floor (1000 * L ^ 2) : ℕ) : ℝ) = (W S : ℝ) := by
          simp [W, L, pow_two]
        have hgap : 512 * L ^ 2 ≤ 1000 * L ^ 2 - 1 := by nlinarith
        calc
          512 * L ^ 2 ≤ 1000 * L ^ 2 - 1 := hgap
          _ ≤ ((Nat.floor (1000 * L ^ 2) : ℕ) : ℝ) := hsub
          _ = (W S : ℝ) := hWeq
      have hdmax_lt_W : dmaxStr < W S := by
        have hltR : (dmaxStr : ℝ) < (W S : ℝ) := by
          rw [hdmaxR]
          linarith
        exact_mod_cast hltR
      have hWp : W S ≤ p := le_of_not_gt hpW
      have hdmax_lt_p : dmaxStr < p := lt_of_lt_of_le hdmax_lt_W hWp
      have hdmax_le_S : dmaxStr ≤ S :=
        le_trans (le_of_lt hdmax_lt_W) hW_le_S
      have hdmax_le_M : dmaxStr ≤ min ((S * W S) / p ^ a) S := by
        apply le_min
        · rw [Nat.le_div_iff_mul_le hpApos]
          calc
            dmaxStr * p ^ a ≤ W S * p ^ a :=
              Nat.mul_le_mul_right (p ^ a) (le_of_lt hdmax_lt_W)
            _ ≤ W S * S := Nat.mul_le_mul_left (W S) hpA_le_S
            _ = S * W S := Nat.mul_comm _ _
        · exact hdmax_le_S
      obtain ⟨g, hcap⟩ := Layer.exists_pow_two_cappedScale
        (min ((S * W S) / p ^ a) S) dmaxStr hdmax_pos hdmax_le_M
      let G : ℕ := 2 ^ g
      have hGpow : ∃ j : ℕ, G = 2 ^ j := ⟨g, rfl⟩
      have hGpos : 0 < G := hcap.1
      let rG : ZMod p := r * (G : ZMod p)
      have hprod : (p : ℝ) ≤
          (∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ)) :=
        structured_product_ge hS hQ256 hQpow hQ8 hpS
      obtain ⟨D, hDbox, hDinvD, hDcostD⟩ :=
        hStruct Q p rG hQ256 hQpow hp hp3 hdmax_lt_p hprod
      have hDpos : ∀ d ∈ D, 1 ≤ d := fun d hd => (hDbox d hd).1
      have hDled : ∀ d ∈ D, d ≤ dmaxStr := fun d hd => (hDbox d hd).2
      have hDfac : ∀ d ∈ D, d < p := by
        intro d hd
        exact lt_of_le_of_lt (hDled d hd) hdmax_lt_p
      obtain ⟨K, hKprops, hKinv, hKcost⟩ := scaled_pool_witness
        (S := S) (p := p) (a := a) (M := min ((S * W S) / p ^ a) S)
        (G := G) (dmax := dmaxStr) (R := 4) (D := D) (r := r)
        hp hp3 hGpow hcap (min_le_right _ _) (min_le_left _ _)
        hDpos hDled hDfac hDinvD hDcostD
      refine ⟨K, hKprops, hKinv, ?_⟩
      rw [cost_structured hp2 hpW]
      have h_pa_ge : W S ≤ p ^ a := by
        have h1 : p ^ (1 : ℕ) ≤ p ^ a :=
          pow_le_pow_right' (by omega : 1 ≤ p) ha1
        have h2 : p ≤ p ^ a := by simpa using h1
        exact le_trans hWp h2
      have hcomp := four_div_G_le_structured (S := S) (pA := p ^ a)
        (dmax := dmaxStr) (G := G) hSpos hWpos hpApos h_pa_ge hpA_le_S hGpos hcap
        (le_of_lt hdmax_lt_W)
      have hcast : ((p ^ a : ℕ) : ℝ) = (p : ℝ) ^ a := by
        rw [Nat.cast_pow]
      simpa [hcast] using hKcost.trans hcomp

/-! ## Total-cost estimate for the concrete cost function -/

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

lemma primeCost_two_le (S : ℕ) : primeCost S (cost S) 2 ≤ 1 := by
  unfold primeCost
  rw [sum_Icc_one_eq_sum_range]
  have hsum_eq :
      (∑ a ∈ Finset.range (Nat.log 2 S),
          (1 : ℝ) / ((2 : ℕ) : ℝ) ^ (a + 1) * cost S 2 (a + 1)) =
      ∑ a ∈ Finset.range (Nat.log 2 S),
          (1 : ℝ) / ((2 : ℕ) : ℝ) ^ (a + 1) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [cost_two]
    ring
  rw [hsum_eq]
  have hgeom := Layer.sum_inv_pow_le_inv_sub_one 2 (by norm_num) (Nat.log 2 S)
  have hgeom1 : (∑ x ∈ Finset.range (Nat.log 2 S),
      (1 : ℝ) / (2 : ℝ) ^ (x + 1)) ≤ 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hgeom
  simpa using hgeom1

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

lemma primeCost_odd_ltW_le {S p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpW : p < W S) (hS : 0 < S) (hW : 0 < W S) :
    primeCost S (cost S) p ≤
      4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
        (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := by
  let f : ℕ → ℝ := fun a => (1 : ℝ) / (p : ℝ) ^ a * cost S p a
  let e : ℕ := p.log S
  let Lset : Finset ℕ :=
    (Finset.range e).filter (fun a => p ^ (a + 1) ≤ W S)
  let Hset : Finset ℕ :=
    (Finset.range e).filter (fun a => ¬ p ^ (a + 1) ≤ W S)
  have hshift : primeCost S (cost S) p =
      ∑ a ∈ Finset.range e, f (a + 1) := by
    unfold primeCost
    rw [sum_Icc_one_eq_sum_range]
  have hsplit : (∑ a ∈ Finset.range e, f (a + 1)) =
      (∑ a ∈ Lset, f (a + 1)) + (∑ a ∈ Hset, f (a + 1)) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range e)
      (fun a => p ^ (a + 1) ≤ W S) (fun a => f (a + 1))
    exact h.symm
  have hlow : (∑ a ∈ Lset, f (a + 1)) ≤
      4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) := by
    have hcost : ∀ a ∈ Lset, f (a + 1) ≤
        (4 * (p : ℝ) / (S : ℝ)) * (1 / (p : ℝ) ^ (a + 1)) := by
      intro a ha
      have hpaW := (Finset.mem_filter.mp ha).2
      have hterm : cost S p (a + 1) = 4 * (p : ℝ) / (S : ℝ) :=
        cost_odd_low hp2 hpW hpaW
      simp only [f, hterm]
      apply le_of_eq
      ring
    have hsumle := Finset.sum_le_sum hcost
    have hgeom := Layer.sum_inv_pow_le_inv_sub_one_of_subset p hp.one_lt
      (show Lset ⊆ Finset.range e from Finset.filter_subset _ _)
    have hcoef : (0 : ℝ) ≤ 4 * (p : ℝ) / (S : ℝ) := by positivity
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
          have hden : (p : ℝ) - 1 ≠ 0 := by nlinarith
          field_simp [show (S : ℝ) ≠ 0 by positivity, hden]
  have hhigh : (∑ a ∈ Hset, f (a + 1)) ≤
      (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := by
    have hcost : ∀ a ∈ Hset, f (a + 1) ≤
        8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
      intro a ha
      have hnot := (Finset.mem_filter.mp ha).2
      have hterm : cost S p (a + 1) =
          8 * (p : ℝ) * ((p : ℝ) ^ (a + 1)) /
            ((S : ℝ) * (W S : ℝ)) :=
        cost_odd_high hp2 hpW hnot
      simp only [f, hterm]
      have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ hpR0
      have hSne : (S : ℝ) ≠ 0 := by positivity
      have hWne : (W S : ℝ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp [hpw, hSne, hWne]
    have hsumle := Finset.sum_le_sum hcost
    have hconst : (∑ _a ∈ Hset, 8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) =
        (Hset.card : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcardNat : Hset.card ≤ p.log S := by
      simpa [e, Hset] using Finset.card_filter_le (Finset.range e)
        (fun a => ¬ p ^ (a + 1) ≤ W S)
    have hcard : (Hset.card : ℝ) ≤ (p.log S : ℝ) := by exact_mod_cast hcardNat
    have hC : (0 : ℝ) ≤ 8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcard hC
    calc
      (∑ a ∈ Hset, f (a + 1))
          ≤ (∑ _a ∈ Hset, 8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := hsumle
      _ = (Hset.card : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := hconst
      _ ≤ (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := hmul
  calc
    primeCost S (cost S) p = ∑ a ∈ Finset.range e, f (a + 1) := hshift
    _ = (∑ a ∈ Lset, f (a + 1)) + (∑ a ∈ Hset, f (a + 1)) := hsplit
    _ ≤ 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
          (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) :=
        add_le_add hlow hhigh

lemma primeCost_structured_eq {S p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpW : ¬ p < W S) (hS : 0 < S) :
    primeCost S (cost S) p = 16 * (p.log S : ℝ) / (S : ℝ) := by
  unfold primeCost
  rw [sum_Icc_one_eq_sum_range]
  have hterm : ∀ a : ℕ,
      (1 : ℝ) / (p : ℝ) ^ (a + 1) * cost S p (a + 1) =
        16 / (S : ℝ) := by
    intro a
    rw [cost_structured hp2 hpW]
    have hpR0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpw : (p : ℝ) ^ (a + 1) ≠ 0 := pow_ne_zero _ hpR0
    have hSne : (S : ℝ) ≠ 0 := by positivity
    field_simp [hpw, hSne]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma W_ge_three {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) : 3 ≤ W S := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hb : 10 ^ 9 ≤ Schedule.W L := Schedule.W_ge_billion L hL
  have hWeq : W S = Schedule.W L := by simpa [L] using W_eq_sched S
  rw [hWeq]
  omega

lemma W_mul_L_sq_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (W S : ℝ) * (Real.log (S : ℝ)) ^ 2 ≤ (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have h := Schedule.W_mul_L_sq_le_exp L hL
  have hWeq : Schedule.W L = W S := by simpa [L] using (W_eq_sched S).symm
  rw [hWeq, Real.exp_log hSposR] at h
  exact h

lemma card_primes_large_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ))
    {Q : Finset ℕ} (hQsub : Q ⊆ Nat.primesLE S)
    (hlarge : ∀ p ∈ Q, S < p ^ 2) :
    (Q.card : ℝ) ≤
      2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hLpos : (0 : ℝ) < L := by linarith
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hterm : ∀ p ∈ Q, L / 2 ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpP := hQsub hp
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    have hsq_nat : S < p ^ 2 := hlarge p hp
    have hsq : (S : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hsq_nat
    have hlog := Real.log_lt_log hSposR hsq
    have hlog2 : Real.log ((p : ℝ) ^ 2) = 2 * Real.log (p : ℝ) := by
      rw [Real.log_pow]
      norm_num
    have hlogS : Real.log (S : ℝ) = L := rfl
    rw [hlog2, hlogS] at hlog
    linarith
  have hsum_ge : (∑ p ∈ Q, L / 2) ≤
      ∑ p ∈ Q, Real.log (p : ℝ) :=
    Finset.sum_le_sum hterm
  have hsum_le_all : (∑ p ∈ Q, Real.log (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hQsub
    intro p hpP _
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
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
  have hbound : (Q.card : ℝ) * (L / 2) ≤ Real.log 4 * (S : ℝ) := by
    calc
      (Q.card : ℝ) * (L / 2) = ∑ p ∈ Q, L / 2 := hleft.symm
      _ ≤ ∑ p ∈ Q, Real.log (p : ℝ) := hsum_ge
      _ ≤ ∑ p ∈ Nat.primesLE S, Real.log (p : ℝ) := hsum_le_all
      _ ≤ Real.log 4 * (S : ℝ) := htheta
  rw [le_div_iff₀ hLpos]
  nlinarith

lemma structured_degrees_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (∑ p ∈ (Nat.primesLE S).filter (fun p => W S ≤ p), (p.log S : ℝ))
      ≤ 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * Real.log (S : ℝ) * Real.sqrt (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  let Pbig : Finset ℕ :=
    (Nat.primesLE S).filter (fun p => W S ≤ p)
  let Plarge : Finset ℕ := Pbig.filter (fun p => S < p ^ 2)
  let Pmid : Finset ℕ := Pbig.filter (fun p => ¬ S < p ^ 2)
  have hsplit : (∑ p ∈ Pbig, (p.log S : ℝ)) =
      (∑ p ∈ Plarge, (p.log S : ℝ)) + (∑ p ∈ Pmid, (p.log S : ℝ)) := by
    have h := Finset.sum_filter_add_sum_filter_not Pbig (fun p => S < p ^ 2)
      (fun p => (p.log S : ℝ))
    exact h.symm
  have hPlarge_sub : Plarge ⊆ Nat.primesLE S :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hlarge_terms : ∀ p ∈ Plarge, (p.log S : ℝ) = 1 := by
    intro p hp
    have hpbig := (Finset.mem_filter.mp hp).1
    have hlarge : S < p ^ 2 := (Finset.mem_filter.mp hp).2
    have hpP := (Finset.mem_filter.mp hpbig).1
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
    have hpS : p ≤ S := (Nat.mem_primesLE.mp hpP).1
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
    exact card_primes_large_le hS hPlarge_sub (fun p hp => (Finset.mem_filter.mp hp).2)
  have hmid_terms : ∀ p ∈ Pmid, (p.log S : ℝ) ≤ 2 * L := by
    intro p hp
    have hpbig := (Finset.mem_filter.mp hp).1
    have hnot : ¬ S < p ^ 2 := (Finset.mem_filter.mp hp).2
    have hsq : p ^ 2 ≤ S := by omega
    have hpP := (Finset.mem_filter.mp hpbig).1
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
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
    have hpP := (Finset.mem_filter.mp hpbig).1
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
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
    (∑ p ∈ (Nat.primesLE S).filter (fun p => W S ≤ p), (p.log S : ℝ))
        = ∑ p ∈ Pbig, (p.log S : ℝ) := rfl
    _ = (∑ p ∈ Plarge, (p.log S : ℝ)) + (∑ p ∈ Pmid, (p.log S : ℝ)) := hsplit
    _ ≤ 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * L * Real.sqrt (S : ℝ) := add_le_add hlarge_bound hmid_bound
    _ = 2 * Real.log 4 * (S : ℝ) / Real.log (S : ℝ) +
          4 * Real.log (S : ℝ) * Real.sqrt (S : ℝ) := by rfl

lemma small_primeCost_pointwise {S p : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ))
    (hp : p.Prime) (hp2 : p ≠ 2) (hpW : p < W S) :
    primeCost S (cost S) p ≤
      6 / (S : ℝ) + 16 * Real.log (S : ℝ) / (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hWpos : 0 < W S := W_pos_of_exp hS
  have hWposR : (0 : ℝ) < (W S : ℝ) := by exact_mod_cast hWpos
  have hbase := primeCost_odd_ltW_le hp hp2 hpW hSpos hWpos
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
  have hpWle : (p : ℝ) ≤ (W S : ℝ) := by exact_mod_cast (le_of_lt hpW)
  have hcoef_le : 8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ)) ≤ 8 / (S : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hSposR hWposR) hSposR]
    have hmul : (p : ℝ) * (S : ℝ) ≤ (W S : ℝ) * (S : ℝ) :=
      mul_le_mul_of_nonneg_right hpWle hSposR.le
    nlinarith
  have hcoef_nonneg : (0 : ℝ) ≤ 8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ)) := by
    positivity
  have he_nonneg : (0 : ℝ) ≤ (p.log S : ℝ) := Nat.cast_nonneg _
  have hterm2 : (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) ≤
      16 * L / (S : ℝ) := by
    have hmul := mul_le_mul he_le hcoef_le hcoef_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)
    calc
      (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ)))
          ≤ (2 * L) * (8 / (S : ℝ)) := hmul
      _ = 16 * L / (S : ℝ) := by ring
  calc
    primeCost S (cost S) p
        ≤ 4 * (p : ℝ) / ((S : ℝ) * ((p : ℝ) - 1)) +
            (p.log S : ℝ) * (8 * (p : ℝ) / ((S : ℝ) * (W S : ℝ))) := hbase
    _ ≤ 6 / (S : ℝ) + 16 * L / (S : ℝ) := add_le_add hterm1 hterm2
    _ = 6 / (S : ℝ) + 16 * Real.log (S : ℝ) / (S : ℝ) := by rfl

lemma small_primeCosts_le {S : ℕ} (hS : Real.exp 1000 ≤ (S : ℝ)) :
    (∑ p ∈ (Nat.primesLE S).filter (fun p => p < W S), primeCost S (cost S) p)
      ≤ 1 + 6 / (Real.log (S : ℝ)) ^ 2 + 16 / Real.log (S : ℝ) := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  let Psmall : Finset ℕ := (Nat.primesLE S).filter (fun p => p < W S)
  let P2 : Finset ℕ := Psmall.filter (fun p => p = 2)
  let Podd : Finset ℕ := Psmall.filter (fun p => ¬ p = 2)
  have hsplit : (∑ p ∈ P2, primeCost S (cost S) p) +
      (∑ p ∈ Podd, primeCost S (cost S) p) =
      ∑ p ∈ Psmall, primeCost S (cost S) p := by
    have h := Finset.sum_filter_add_sum_filter_not Psmall (fun p => p = 2)
      (fun p => primeCost S (cost S) p)
    simpa [P2, Podd] using h
  have hP2_sum : (∑ p ∈ P2, primeCost S (cost S) p) ≤ 1 := by
    have hterms : ∀ p ∈ P2, primeCost S (cost S) p = primeCost S (cost S) 2 := by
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
    have hpc2_le : primeCost S (cost S) 2 ≤ 1 := primeCost_two_le S
    have hpc2_nonneg : (0 : ℝ) ≤ primeCost S (cost S) 2 := by
      unfold primeCost
      apply Finset.sum_nonneg
      intro a _
      rw [cost_two]
      positivity
    calc
      (P2.card : ℝ) * primeCost S (cost S) 2
          ≤ 1 * primeCost S (cost S) 2 :=
            mul_le_mul_of_nonneg_right hcardR hpc2_nonneg
      _ = primeCost S (cost S) 2 := by ring
      _ ≤ 1 := hpc2_le
  have hPodd_point : ∀ p ∈ Podd, primeCost S (cost S) p ≤
      6 / (S : ℝ) + 16 * L / (S : ℝ) := by
    intro p hp
    have hpPsmall := (Finset.mem_filter.mp hp).1
    have hp2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
    have hpP := (Finset.mem_filter.mp hpPsmall).1
    have hpW : p < W S := (Finset.mem_filter.mp hpPsmall).2
    have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
    have h := small_primeCost_pointwise hS hpprime hp2 hpW
    simpa [L] using h
  have hPodd_sum : (∑ p ∈ Podd, primeCost S (cost S) p) ≤
      (Podd.card : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
    have hsumle := Finset.sum_le_sum hPodd_point
    have hconst : (∑ _p ∈ Podd, (6 / (S : ℝ) + 16 * L / (S : ℝ))) =
        (Podd.card : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hsumle.trans_eq hconst
  have hPodd_sub : Podd ⊆ Finset.range (W S) := by
    intro p hp
    have hpPsmall := (Finset.mem_filter.mp hp).1
    have hpW : p < W S := (Finset.mem_filter.mp hpPsmall).2
    exact Finset.mem_range.mpr hpW
  have hcardW : Podd.card ≤ W S := by
    have hc := Finset.card_le_card hPodd_sub
    simpa using hc
  have hcardWR : (Podd.card : ℝ) ≤ (W S : ℝ) := by exact_mod_cast hcardW
  have hC_nonneg : (0 : ℝ) ≤ 6 / (S : ℝ) + 16 * L / (S : ℝ) := by
    have hLnn : 0 ≤ L := by linarith
    positivity
  have hPodd_bound : (∑ p ∈ Podd, primeCost S (cost S) p) ≤
      (W S : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) := by
    exact hPodd_sum.trans (mul_le_mul_of_nonneg_right hcardWR hC_nonneg)
  have hWLsq : (W S : ℝ) * L ^ 2 ≤ (S : ℝ) := by
    have h := W_mul_L_sq_le hS
    simpa [L] using h
  have hLpos : (0 : ℝ) < L := by linarith
  have htermW : 6 * ((W S : ℝ) / (S : ℝ)) ≤ 6 / L ^ 2 := by
    rw [show 6 * ((W S : ℝ) / (S : ℝ)) = 6 * (W S : ℝ) / (S : ℝ) by ring]
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    rw [div_le_div_iff₀ hSposR hL2pos]
    have h := mul_le_mul_of_nonneg_left hWLsq (by norm_num : (0 : ℝ) ≤ 6)
    nlinarith
  have htermLW : 16 * L * ((W S : ℝ) / (S : ℝ)) ≤ 16 / L := by
    rw [show 16 * L * ((W S : ℝ) / (S : ℝ)) =
        16 * L * (W S : ℝ) / (S : ℝ) by ring]
    rw [div_le_div_iff₀ hSposR hLpos]
    have h := mul_le_mul_of_nonneg_left hWLsq (by norm_num : (0 : ℝ) ≤ 16)
    have hid : 16 * L * (W S : ℝ) * L = 16 * ((W S : ℝ) * L ^ 2) := by ring
    rw [hid]
    linarith
  have hconst_le : (W S : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) ≤
      6 / L ^ 2 + 16 / L := by
    have hcalc : (W S : ℝ) * (6 / (S : ℝ) + 16 * L / (S : ℝ)) =
        6 * ((W S : ℝ) / (S : ℝ)) + 16 * L * ((W S : ℝ) / (S : ℝ)) := by
      field_simp [show (S : ℝ) ≠ 0 by positivity]
    rw [hcalc]
    exact add_le_add htermW htermLW
  have hPodd_final : (∑ p ∈ Podd, primeCost S (cost S) p) ≤
      6 / L ^ 2 + 16 / L := hPodd_bound.trans hconst_le
  have htotal : (∑ p ∈ Psmall, primeCost S (cost S) p) ≤
      1 + 6 / L ^ 2 + 16 / L := by
    linarith [hP2_sum, hPodd_final, hsplit]
  simpa [Psmall, L, add_assoc] using htotal

theorem totalCost_lt_three_halves {S : ℕ}
    (hS : Real.exp 1000 ≤ (S : ℝ)) :
    totalCost S (cost S) < 3 / 2 := by
  let L := Real.log (S : ℝ)
  have hL : 1000 ≤ L := log_ge_1000 hS
  have hLpos : (0 : ℝ) < L := by linarith
  have hSposR : (0 : ℝ) < (S : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hSpos : 0 < S := Nat.cast_pos.mp hSposR
  have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSposR
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (S : ℝ) := Real.sqrt_pos.mpr hSposR
  have hsqrt_sq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) :=
    Real.mul_self_sqrt hSposR.le
  let Psmall : Finset ℕ := (Nat.primesLE S).filter (fun p => p < W S)
  let Pbig : Finset ℕ := (Nat.primesLE S).filter (fun p => W S ≤ p)
  let pc : ℕ → ℝ := fun p => primeCost S (cost S) p
  have hsplit : (∑ p ∈ Psmall, pc p) + (∑ p ∈ Pbig, pc p) =
      ∑ p ∈ Nat.primesLE S, pc p := by
    have h := Finset.sum_filter_add_sum_filter_not (Nat.primesLE S)
      (fun p => p < W S) pc
    simpa [Psmall, Pbig] using h
  have hsmall := small_primeCosts_le hS
  have hsmall' : (∑ p ∈ Psmall, pc p) ≤
      1 + 6 / L ^ 2 + 16 / L := by
    simpa [Psmall, pc, L] using hsmall
  have hbig_eq : (∑ p ∈ Pbig, pc p) =
      (16 / (S : ℝ)) * (∑ p ∈ Pbig, (p.log S : ℝ)) := by
    have hterms : ∀ p ∈ Pbig, pc p = 16 * (p.log S : ℝ) / (S : ℝ) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hpW : W S ≤ p := (Finset.mem_filter.mp hp).2
      have hp2ne : p ≠ 2 := by
        have hW3 : 3 ≤ W S := W_ge_three hS
        omega
      have hpWnot : ¬ p < W S := by omega
      have hpprime : p.Prime := (Nat.mem_primesLE.mp hpP).2
      exact primeCost_structured_eq hpprime hp2ne hpWnot hSpos
    rw [Finset.sum_congr rfl hterms, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    field_simp [hSne]
  have hE : (∑ p ∈ Pbig, (p.log S : ℝ)) ≤
      2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ) := by
    have h := structured_degrees_le hS
    simpa [Pbig, L] using h
  have hsqrt_div : Real.sqrt (S : ℝ) / (S : ℝ) =
      1 / Real.sqrt (S : ℝ) := by
    field_simp [ne_of_gt hsqrt_pos, hSne]
    nlinarith [hsqrt_sq]
  have hbig_bound : (∑ p ∈ Pbig, pc p) ≤
      32 * Real.log 4 / L + 64 * L / Real.sqrt (S : ℝ) := by
    rw [hbig_eq]
    have hcoef : (0 : ℝ) ≤ 16 / (S : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hE hcoef
    calc
      (16 / (S : ℝ)) * (∑ p ∈ Pbig, (p.log S : ℝ))
          ≤ (16 / (S : ℝ)) *
              (2 * Real.log 4 * (S : ℝ) / L + 4 * L * Real.sqrt (S : ℝ)) := hmul
      _ = 32 * Real.log 4 / L + 64 * L * (Real.sqrt (S : ℝ) / (S : ℝ)) := by
          field_simp [hSne, ne_of_gt hLpos]
          ring
      _ = 32 * Real.log 4 / L + 64 * L / Real.sqrt (S : ℝ) := by
          rw [hsqrt_div]
          ring
  have hlog4_le3 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (x := (4 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have hbig_num : 32 * Real.log 4 / L + 64 * L / Real.sqrt (S : ℝ) ≤
      96 / 1000 + 1 / 1000 := by
    have h32 : 32 * Real.log 4 / L ≤ 96 / 1000 := by
      rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [hlog4_le3, hL]
    have hsqrt_lower : (L / 4) ^ 4 ≤ Real.sqrt (S : ℝ) := by
      have hq := Schedule.quarter_pow_eight_le_exp L (by linarith)
      have hSexp : Real.exp L = (S : ℝ) := Real.exp_log hSposR
      rw [hSexp] at hq
      have hsq : ((L / 4) ^ 4) ^ 2 ≤ (S : ℝ) := by
        calc
          ((L / 4) ^ 4) ^ 2 = (L / 4) ^ 8 := by ring
          _ ≤ (S : ℝ) := hq
      exact Real.le_sqrt_of_sq_le hsq
    have hquarter_pos : (0 : ℝ) < (L / 4) ^ 4 := by positivity
    have hnum_nonneg : (0 : ℝ) ≤ 64 * L := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsqrt_lower hnum_nonneg
    have hdivle : 64 * L / Real.sqrt (S : ℝ) ≤ 64 * L / (L / 4) ^ 4 := by
      rw [div_le_div_iff₀ hsqrt_pos hquarter_pos]
      exact hmul
    have hdiv_eq : 64 * L / (L / 4) ^ 4 = 16384 / L ^ 3 := by
      field_simp [ne_of_gt hLpos]
      ring
    rw [hdiv_eq] at hdivle
    have hL3 : (1000 : ℝ) ^ 3 ≤ L ^ 3 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL 3
    have h64 : 16384 / L ^ 3 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 3)
        (by norm_num : (0 : ℝ) < 1000)]
      nlinarith [hL3]
    linarith
  have hsmall_num : 1 + 6 / L ^ 2 + 16 / L ≤
      1 + 6 / 1000 + 16 / 1000 := by
    have hLsq : (1000 : ℝ) ≤ L ^ 2 := by nlinarith
    have h1 : 6 / L ^ 2 ≤ 6 / 1000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)
        (by norm_num : (0 : ℝ) < 1000)]
      nlinarith
    have h2 : 16 / L ≤ 16 / 1000 := by
      rw [div_le_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith
    linarith
  have htotal_le : totalCost S (cost S) ≤
      (1 + 6 / 1000 + 16 / 1000) + (96 / 1000 + 1 / 1000) := by
    unfold totalCost
    rw [← hsplit]
    exact add_le_add (hsmall'.trans hsmall_num) (hbig_bound.trans hbig_num)
  have hnum : (1 + 6 / 1000 + 16 / 1000 : ℝ) + (96 / 1000 + 1 / 1000) <
      (3 : ℝ) / 2 := by norm_num
  linarith

end Erdos311DirectOracle

/- Provenance: FinalAssembly.lean body (lines 21-1015). -/

namespace Erdos311AssemblyGlobal

noncomputable def log2Threshold : ℕ := Nat.ceil (Real.exp 1000)

/-- Mirrored from `Erdos311PhaseMix.TailC0`. -/
def TailC0 : Prop :=
  (∀ Q : ℕ, 64 ≤ Q → (∃ k : ℕ, Q = 2 ^ k) →
      (13 / 10 : ℝ) * (Q : ℝ) ≤ Chebyshev.theta (2 * (Q : ℝ))) ∧
  (∀ S : ℕ, Real.exp 1000 ≤ (S : ℝ) →
      (∑ p ∈ Nat.primesLE S,
          (Real.log (p : ℝ)) ^ (2 : ℕ) / (p : ℝ)) ≤
        (694 / 1000 : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ))

/-- Mirror of Lane D's `StructuredPoolAssembly` (without the `TailC0`
argument). -/
def StructuredPoolAssembly : Prop :=
  ∀ S : ℕ, log2Threshold ≤ S →
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
      (∀ n ∈ B, (n : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ)) ∧
      (∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ)) = (Nat.lcmUpto S : ℝ) - 1)

/-- Explicit local pool oracle used by the global assembly.  For every prime
`p ≤ S`, level `1 ≤ a ≤ p.log S`, and residue `r : ZMod p`, it supplies a
finset of cofactors `k` whose prime factors are all strictly below `p`
(hence `p ∤ k`), with `k ≤ S`, `p^a k ≤ N`, inverse sum `r` modulo `p`,
and reciprocal cost bounded by `c p a`. -/
def PoolOracle (S N : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ (p a : ℕ), p.Prime → 1 ≤ a → a ≤ p.log S → ∀ r : ZMod p,
    ∃ K : Finset ℕ,
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ N) ∧
      (∑ k ∈ K, ((k : ZMod p)⁻¹)) = r ∧
      (∑ k ∈ K, (1 : ℝ) / (k : ℝ)) ≤ c p a

/-- Per-prime cost aggregate appearing in the global bound. -/
noncomputable def primeCost (S : ℕ) (c : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (p.log S), (1 : ℝ) / (p : ℝ) ^ a * c p a

/-- Total cost hypothesis over all primes `≤ S`. -/
noncomputable def totalCost (S : ℕ) (c : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE S, primeCost S c p

/-! ## Basic arithmetic infrastructure -/

section Basic

variable {S N : ℕ} {c : ℕ → ℕ → ℝ}

lemma lcmUpto_dvd_of_le {k S : ℕ} (hk1 : 1 ≤ k) (hkS : k ≤ S) :
    k ∣ Nat.lcmUpto S := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (s := Finset.Icc 1 S) (f := id)
    (b := k) (by simp [hk1, hkS])

lemma pow_log_dvd_lcmUpto {S p : ℕ} (hp : p.Prime) :
    p ^ p.log S ∣ Nat.lcmUpto S := by
  have h : p ^ p.log S = p ^ (Nat.lcmUpto S).factorization p := by
    rw [Nat.factorization_lcmUpto S hp]
  rw [h]
  exact Nat.ordProj_dvd (Nat.lcmUpto S) p

lemma pow_log_mul_div_lcmUpto (S p : ℕ) (hp : p.Prime) :
    p ^ p.log S * (Nat.lcmUpto S / p ^ p.log S) = Nat.lcmUpto S := by
  have h : p ^ p.log S = p ^ (Nat.lcmUpto S).factorization p := by
    rw [Nat.factorization_lcmUpto S hp]
  rw [h]
  exact Nat.ordProj_mul_ordCompl_eq_self (Nat.lcmUpto S) p

lemma prime_not_dvd_div_lcmUpto (S p : ℕ) (hp : p.Prime) :
    ¬ p ∣ Nat.lcmUpto S / p ^ p.log S := by
  have h : p ^ p.log S = p ^ (Nat.lcmUpto S).factorization p := by
    rw [Nat.factorization_lcmUpto S hp]
  rw [h]
  exact Nat.not_dvd_ordCompl hp (Nat.lcmUpto_ne_zero S)

lemma prime_not_dvd_of_factors_lt {p k : ℕ} (hp : p.Prime)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ k → q < p) : ¬ p ∣ k := by
  intro hpk
  exact lt_irrefl p (hfac p hp hpk)

lemma term_prime_factors_le {p a k q : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ k → r < p)
    (hq : q.Prime) (hqn : q ∣ p ^ a * k) : q ≤ p := by
  rcases hq.dvd_mul.mp hqn with hqp | hqk
  · exact le_of_eq (Nat.prime_eq_prime_of_dvd_pow hq hp hqp)
  · exact le_of_lt (hfac q hq hqk)

lemma denom_dvd_lcmUpto {p a k : ℕ} (hp : p.Prime) (hpS : p ≤ S)
    (ha : 1 ≤ a) (hae : a ≤ p.log S) (hk1 : 1 ≤ k) (hkS : k ≤ S)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ k → q < p) :
    p ^ a * k ∣ Nat.lcmUpto S := by
  have hpk : ¬ p ∣ k := prime_not_dvd_of_factors_lt hp hfac
  have hcop : Nat.Coprime (p ^ a) k := by
    rw [Nat.coprime_pow_left_iff (by omega : 0 < a)]
    exact (hp.coprime_iff_not_dvd).mpr hpk
  have hpa : p ^ a ∣ Nat.lcmUpto S :=
    (pow_dvd_pow p hae).trans (pow_log_dvd_lcmUpto hp)
  have hk : k ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le hk1 hkS
  exact hcop.mul_dvd_of_dvd_of_dvd hpa hk

lemma prime_power_dvd_numer_of_larger
    {p a k q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqS : q ≤ S) (ha : 1 ≤ a) (hae : a ≤ p.log S)
    (hk1 : 1 ≤ k) (hkS : k ≤ S)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ k → r < p) :
    q ^ q.log S ∣ Nat.lcmUpto S / (p ^ a * k) := by
  have hpS : p ≤ S := le_trans (le_of_lt hpq) hqS
  have hden : p ^ a * k ∣ Nat.lcmUpto S :=
    denom_dvd_lcmUpto hp hpS ha hae hk1 hkS hfac
  have hqpow : q ^ q.log S ∣ Nat.lcmUpto S := pow_log_dvd_lcmUpto hq
  have hqndvd : ¬ q ∣ p ^ a * k := by
    intro hqden
    rcases hq.dvd_mul.mp hqden with hqpa | hqk
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpa
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
    · have := hfac q hq hqk
      omega
  have hqdv : q ∣ Nat.lcmUpto S := lcmUpto_dvd_of_le hq.one_le hqS
  have hlog : 0 < q.log S := by
    have hfact := (hq.dvd_iff_one_le_factorization (Nat.lcmUpto_ne_zero S)).mp hqdv
    rw [Nat.factorization_lcmUpto S hq] at hfact
    omega
  have hcop : Nat.Coprime (q ^ q.log S) (p ^ a * k) := by
    rw [Nat.coprime_pow_left_iff hlog]
    exact (hq.coprime_iff_not_dvd).mpr hqndvd
  have hq_dvd_mul : q ^ q.log S ∣ (p ^ a * k) * (Nat.lcmUpto S / (p ^ a * k)) := by
    rw [Nat.mul_div_cancel' hden]
    exact hqpow
  exact hcop.dvd_of_dvd_mul_left hq_dvd_mul

end Basic

/-! ## Denominator maps and injectivity -/

/-- A stage term is indexed by `(p,a,k)` and represents the denominator
`p^a * k`. -/
def denom (x : ℕ × ℕ × ℕ) : ℕ := x.1 ^ x.2.1 * x.2.2

/-- The corresponding integer coefficient `Q / (p^a k)`. -/
def qnumer (S : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := Nat.lcmUpto S / denom x

lemma denom_pos {p a k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    0 < denom (p, a, k) := by
  unfold denom
  simp only
  exact Nat.mul_pos (pow_pos hp.pos a) (by omega)

lemma denom_injective_on (A : Finset (ℕ × ℕ × ℕ))
    (hpA : ∀ x ∈ A, x.1.Prime)
    (haA : ∀ x ∈ A, 1 ≤ x.2.1)
    (haeA : ∀ x ∈ A, x.2.1 ≤ x.1.log S)
    (hkA : ∀ x ∈ A, 1 ≤ x.2.2)
    (hkSA : ∀ x ∈ A, x.2.2 ≤ S)
    (hfacA : ∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x.2.2 → q < x.1) :
    ∀ x ∈ A, ∀ y ∈ A, denom x = denom y → x = y := by
  intro x hx y hy hxy
  rcases x with ⟨p, a, k⟩
  rcases y with ⟨q, b, l⟩
  simp only [denom] at hxy
  have hp : p.Prime := hpA (p, a, k) hx
  have hq : q.Prime := hpA (q, b, l) hy
  have ha1 : 1 ≤ a := haA (p, a, k) hx
  have hb1 : 1 ≤ b := haA (q, b, l) hy
  have hk1 : 1 ≤ k := hkA (p, a, k) hx
  have hl1 : 1 ≤ l := hkA (q, b, l) hy
  have hfacx : ∀ r : ℕ, r.Prime → r ∣ k → r < p := hfacA (p, a, k) hx
  have hfacy : ∀ r : ℕ, r.Prime → r ∣ l → r < q := hfacA (q, b, l) hy
  have hpk : ¬ p ∣ k := prime_not_dvd_of_factors_lt hp hfacx
  have hql : ¬ q ∣ l := prime_not_dvd_of_factors_lt hq hfacy
  have hpq : p = q := by
    rcases lt_trichotomy p q with hlt | heq | hgt
    · exfalso
      have hq_dvd_left : q ∣ p ^ a * k := by
        rw [hxy]
        exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega : b ≠ 0)) l
      rcases hq.dvd_mul.mp hq_dvd_left with hqpa | hqk
      · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpa
        have heq2 : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        omega
      · have := hfacx q hq hqk
        omega
    · exact heq
    · exfalso
      have hp_dvd_right : p ∣ q ^ b * l := by
        have hleft : p ∣ p ^ a * k := by
          exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) k
        rwa [hxy] at hleft
      rcases hp.dvd_mul.mp hp_dvd_right with hpqb | hpl
      · have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpqb
        have heq2 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq'
        omega
      · have := hfacy p hp hpl
        omega
  subst q
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      obtain ⟨d, hb⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
      have hdpos : 0 < d := by omega
      have hxy' : p ^ a * k = p ^ a * (p ^ d * l) := by
        calc
          p ^ a * k = p ^ b * l := hxy
          _ = p ^ (a + d) * l := by rw [hb]
          _ = (p ^ a * p ^ d) * l := by rw [pow_add]
          _ = p ^ a * (p ^ d * l) := by rw [mul_assoc]
      have hk_eq : k = p ^ d * l :=
        mul_left_cancel₀ (pow_ne_zero a hp.ne_zero) hxy'
      have hpdvd : p ∣ k := by
        rw [hk_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : d ≠ 0)) l
      exact hpk hpdvd
    · exact heq
    · exfalso
      obtain ⟨d, ha⟩ := Nat.exists_eq_add_of_le (le_of_lt hgt)
      have hdpos : 0 < d := by omega
      have hxy' : p ^ b * l = p ^ b * (p ^ d * k) := by
        calc
          p ^ b * l = p ^ a * k := hxy.symm
          _ = p ^ (b + d) * k := by rw [ha]
          _ = (p ^ b * p ^ d) * k := by rw [pow_add]
          _ = p ^ b * (p ^ d * k) := by rw [mul_assoc]
      have hl_eq : l = p ^ d * k :=
        mul_left_cancel₀ (pow_ne_zero b hp.ne_zero) hxy'
      have hpdvd : p ∣ l := by
        rw [hl_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : d ≠ 0)) k
      exact hql hpdvd
  subst b
  have hkl : k = l := mul_left_cancel₀ (pow_ne_zero a hp.ne_zero) hxy
  subst l
  rfl

lemma dvd_div_pow_log_of_not_dvd {S p k : ℕ} (hp : p.Prime)
    (hk : k ∣ Nat.lcmUpto S) (hpk : ¬ p ∣ k) :
    k ∣ Nat.lcmUpto S / p ^ p.log S := by
  have h : p ^ p.log S = p ^ (Nat.lcmUpto S).factorization p := by
    rw [Nat.factorization_lcmUpto S hp]
  rw [h]
  exact Nat.dvd_ordCompl_of_dvd_not_dvd hk hpk

lemma processLevel_exists
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    {p a r T : ℕ} (hp : p.Prime) (hpS : p ≤ S)
    (ha1 : 1 ≤ a) (hae : a ≤ p.log S)
    (hr : r = p.log S - a) (hdiv : p ^ r ∣ T + 1) :
    ∃ (K : Finset ℕ) (T' : ℕ),
      (∀ k ∈ K, 1 ≤ k ∧ k ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧ p ^ a * k ≤ N) ∧
      (∀ k ∈ K, k ∣ Nat.lcmUpto S / p ^ p.log S) ∧
      T' = T + ∑ k ∈ K, qnumer S (p, a, k) ∧
      p ^ (r + 1) ∣ T' + 1 ∧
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
  let qnat : ℕ := (T + 1) / p ^ r
  have hqnat_mul : p ^ r * qnat = T + 1 := by
    simpa [qnat] using Nat.mul_div_cancel' hdiv
  let target : ZMod p := -((qnat : ℕ) : ZMod p)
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
  have hzero_nat : ((qnat + ∑ k ∈ K, mp / k : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add]
    have hsum_cast : (((∑ k ∈ K, mp / k : ℕ) : ℕ) : ZMod p)
        = ∑ k ∈ K, ((mp / k : ℕ) : ZMod p) :=
      map_sum (Nat.castAddMonoidHom (ZMod p)) _ _
    rw [hsum_cast, hsum_div_cast]
    simp [target]
  have hp_dvd_qnat_sum : p ∣ qnat + ∑ k ∈ K, mp / k := by
    have hzero_cast : (((qnat + ∑ k ∈ K, mp / k : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast]
      exact hzero_nat
    have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((qnat + ∑ k ∈ K, mp / k : ℕ) : ℤ)) p).mp hzero_cast
    exact_mod_cast hdz
  refine ⟨K, T + ∑ k ∈ K, qnumer S (p, a, k), hKadm, hKdvd_mp, rfl, ?_, ?_⟩
  · rcases hp_dvd_qnat_sum with ⟨d, hd⟩
    have hTp : T + 1 = p ^ r * qnat := hqnat_mul.symm
    have hTprime : T + (∑ k ∈ K, qnumer S (p, a, k)) + 1
        = p ^ r * (qnat + ∑ k ∈ K, mp / k) := by
      rw [hsum_qnumer]
      calc
        T + p ^ r * (∑ k ∈ K, mp / k) + 1
            = (T + 1) + p ^ r * (∑ k ∈ K, mp / k) := by ring
        _ = p ^ r * qnat + p ^ r * (∑ k ∈ K, mp / k) := by rw [hTp]
        _ = p ^ r * (qnat + ∑ k ∈ K, mp / k) := by ring
    refine ⟨d, ?_⟩
    rw [hTprime, hd, ← mul_assoc, ← pow_succ]
  · have hcost_eq :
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
      _ ≤ (1 : ℝ) / (p : ℝ) ^ a * c p a := by
        gcongr

lemma sum_range_primeCost (S p : ℕ) (c : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range (p.log S),
        (1 : ℝ) / (p : ℝ) ^ (p.log S - i) * c p (p.log S - i))
      = primeCost S c p := by
  classical
  unfold primeCost
  let e := p.log S
  change (∑ i ∈ Finset.range e,
      (1 : ℝ) / (p : ℝ) ^ (e - i) * c p (e - i))
      = ∑ a ∈ Finset.Icc 1 e, (1 : ℝ) / (p : ℝ) ^ a * c p a
  refine Finset.sum_bij'
    (fun i _ => e - i) (fun a _ => e - a) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    omega
  · intro i hi
    rfl

lemma adjustPrime_exists
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    {p : ℕ} (hp : p.Prime) (hpS : p ≤ S) (T : ℕ) :
    ∃ (A : Finset (ℕ × ℕ × ℕ)) (T' : ℕ),
      (∀ x ∈ A, x.1 = p ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ p.log S ∧
        1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
        (∀ q : ℕ, q.Prime → q ∣ x.2.2 → q < p) ∧
        p ^ x.2.1 * x.2.2 ≤ N) ∧
      T' = T + ∑ x ∈ A, qnumer S x ∧
      p ^ p.log S ∣ T' + 1 ∧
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
        p ^ r ∣ T' + 1 ∧
        (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
          ≤ ∑ i ∈ Finset.range r,
              (1 : ℝ) / (p : ℝ) ^ (e - i) * c p (e - i) := by
    intro r hr
    induction r with
    | zero =>
        refine ⟨∅, T, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        · simp
    | succ r ih =>
        have hrle : r ≤ e := by omega
        obtain ⟨A, T1, hAprop, hT1eq, hdiv, hcost⟩ := ih hrle
        let a : ℕ := e - r
        have ha1 : 1 ≤ a := by omega
        have hae : a ≤ e := by omega
        have hae_log : a ≤ p.log S := by simpa [e] using hae
        have hr_eq : r = p.log S - a := by simp [a, e]; omega
        obtain ⟨K, T2, hKadm, hKdvd, hT2eq, hdiv2, hKcost⟩ :=
          processLevel_exists hO hp hpS ha1 hae_log hr_eq hdiv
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
        refine ⟨A ∪ A2, T2, ?_, ?_, hdiv2, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxA2
          · have hpA := hAprop x hxA
            have harith : e - (r + 1) + 1 = e - r := by omega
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
  obtain ⟨A, T', hAprop, hT'eq, hdiv, hcost⟩ := hmain e le_rfl
  refine ⟨A, T', ?_, hT'eq, ?_, ?_⟩
  · intro x hx
    have hx' := hAprop x hx
    have hlow : e - e + 1 ≤ x.2.1 := hx'.2.1
    have hlow1 : 1 ≤ x.2.1 := by omega
    have hle_e : x.2.1 ≤ p.log S := by simpa [e] using hx'.2.2.1
    refine ⟨hx'.1, hlow1, hle_e, hx'.2.2.2.1, hx'.2.2.2.2.1,
      hx'.2.2.2.2.2.1, hx'.2.2.2.2.2.2⟩
  · simpa [e] using hdiv
  · calc
      (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
          ≤ ∑ i ∈ Finset.range e,
              (1 : ℝ) / (p : ℝ) ^ (e - i) * c p (e - i) := hcost
      _ = primeCost S c p := sum_range_primeCost S p c

lemma pow_log_dvd_qnumer_of_prime_lt
    {S q p a k : ℕ} (hq : q.Prime) (hp : p.Prime) (hpS : p ≤ S) (hpq : p < q)
    (ha : 1 ≤ a) (hae : a ≤ p.log S) (hk1 : 1 ≤ k) (hkS : k ≤ S)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ k → r < p) :
    q ^ q.log S ∣ qnumer S (p, a, k) := by
  classical
  have hdvd : denom (p, a, k) ∣ Nat.lcmUpto S :=
    denom_dvd_lcmUpto hp hpS ha hae hk1 hkS hfac
  have hdpos : 0 < denom (p, a, k) := denom_pos hp ha hk1
  have hQpos : 0 < Nat.lcmUpto S := Nat.lcmUpto_pos S
  have hquotpos : 0 < qnumer S (p, a, k) := by
    unfold qnumer
    exact Nat.div_pos (Nat.le_of_dvd hQpos hdvd) hdpos
  have hqnot_d : ¬ q ∣ denom (p, a, k) := by
    intro hqd
    have hd_eq : denom (p, a, k) = p ^ a * k := by unfold denom; simp
    rw [hd_eq] at hqd
    rcases hq.dvd_mul.mp hqd with hqpa | hqk
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpa
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
    · have hlt := hfac q hq hqk
      omega
  have hfactor : (qnumer S (p, a, k)).factorization q = q.log S := by
    unfold qnumer
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply,
      Nat.factorization_lcmUpto S hq,
      Nat.factorization_eq_zero_of_not_dvd hqnot_d, tsub_zero]
  rw [hq.pow_dvd_iff_le_factorization hquotpos.ne']
  rw [hfactor]

/-- The state after processing a downward-closed set of primes `P`: the current
numerator `T` is represented by a set `A` of stage triples whose prime labels lie in `P`,
`T` is their reciprocal numerator sum, and `T + 1` is divisible by every `p^(p.log S)`
for `p ∈ P`. -/
def StageInvariant (S N : ℕ) (c : ℕ → ℕ → ℝ) (P : Finset ℕ) : Prop :=
  ∃ (A : Finset (ℕ × ℕ × ℕ)) (T : ℕ),
    (∀ x ∈ A, x.1 ∈ P) ∧
    (∀ x ∈ A, x.1.Prime ∧ x.1 ≤ S ∧
      1 ≤ x.2.1 ∧ x.2.1 ≤ x.1.log S ∧
      1 ≤ x.2.2 ∧ x.2.2 ≤ S ∧
      (∀ r : ℕ, r.Prime → r ∣ x.2.2 → r < x.1) ∧
      x.1 ^ x.2.1 * x.2.2 ≤ N) ∧
    T = ∑ x ∈ A, qnumer S x ∧
    (∀ q ∈ P, q ^ q.log S ∣ T + 1) ∧
    (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
      ≤ ∑ q ∈ P, primeCost S c q

theorem stageInvariant_primesLE
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c) :
    StageInvariant S N c (Nat.primesLE S) := by
  classical
  have hmain : ∀ P : Finset ℕ, P ⊆ Nat.primesLE S →
      StageInvariant S N c P := by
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
    | insert p s hlt ih =>
        intro hsub
        have hp_mem : p ∈ Nat.primesLE S :=
          hsub (Finset.mem_insert_self p s)
        have hp : p.Prime := Nat.prime_of_mem_primesLE hp_mem
        have hpS : p ≤ S := Nat.le_of_mem_primesLE hp_mem
        have hs_sub : s ⊆ Nat.primesLE S :=
          fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have hps : p ∉ s := by
          intro hps
          have h := hlt p hps
          exact lt_irrefl p h
        obtain ⟨A, T, hA_mem, hA_adm, hT, hdiv, hcost⟩ := ih hs_sub
        obtain ⟨Ap, Tp, hAp_adm, hAp_sum, hdivp, hcostp⟩ :=
          adjustPrime_exists hO hp hpS T
        let Tn : ℕ := T + ∑ x ∈ Ap, qnumer S x
        have hdivp' : p ^ p.log S ∣ Tn + 1 := by
          have hEq : Tp = Tn := hAp_sum
          rwa [hEq] at hdivp
        have hdisj : Disjoint A Ap := by
          rw [Finset.disjoint_left]
          intro x hxA hxAp
          have hxP : x.1 ∈ s := hA_mem x hxA
          have hltpx : p < x.1 := hlt x.1 hxP
          have hxp : x.1 = p := (hAp_adm x hxAp).1
          omega
        refine ⟨A ∪ Ap, Tn, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxAp
          · exact Finset.mem_insert_of_mem (hA_mem x hxA)
          · have hxp : x.1 = p := (hAp_adm x hxAp).1
            rw [hxp]
            exact Finset.mem_insert_self p s
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxAp
          · exact hA_adm x hxA
          · have ha := hAp_adm x hxAp
            refine ⟨?_, ?_, ha.2.1, ?_, ha.2.2.2.1, ha.2.2.2.2.1,
              ?_, ?_⟩
            · rwa [ha.1]
            · rwa [ha.1]
            · rw [ha.1]; exact ha.2.2.1
            · rw [ha.1]; exact ha.2.2.2.2.2.1
            · rw [ha.1]; exact ha.2.2.2.2.2.2
        · rw [Finset.sum_union hdisj]
          unfold Tn
          rw [hT]
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hdivp'
          · have hqs_sub : q ∈ Nat.primesLE S := hs_sub hqs
            have hqprime : q.Prime := Nat.prime_of_mem_primesLE hqs_sub
            have hpq : p < q := hlt q hqs
            have hqold : q ^ q.log S ∣ T + 1 := hdiv q hqs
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
            have hqdvd : q ^ q.log S ∣ (T + 1) + ∑ x ∈ Ap, qnumer S x :=
              dvd_add hqold hqsum
            have hTnplus : Tn + 1 = (T + 1) + ∑ x ∈ Ap, qnumer S x := by
              unfold Tn
              ring
            rw [hTnplus]
            exact hqdvd
        · rw [Finset.sum_insert hps]
          have hsum_union :
              (∑ x ∈ A ∪ Ap, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                = (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                  + (∑ x ∈ Ap, (1 : ℝ) / ((denom x : ℕ) : ℝ)) :=
            Finset.sum_union hdisj
          rw [hsum_union]
          calc
            (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                + (∑ x ∈ Ap, (1 : ℝ) / ((denom x : ℕ) : ℝ))
                ≤ (∑ q ∈ s, primeCost S c q) + primeCost S c p :=
              add_le_add hcost hcostp
            _ = primeCost S c p + ∑ q ∈ s, primeCost S c q := by ring
  exact hmain (Nat.primesLE S) (fun _ hx => hx)

lemma lcmUpto_dvd_of_prime_powers {S T : ℕ}
    (h : ∀ q ∈ Nat.primesLE S, q ^ q.log S ∣ T + 1) :
    Nat.lcmUpto S ∣ T + 1 := by
  classical
  have hQne : Nat.lcmUpto S ≠ 0 := Nat.lcmUpto_ne_zero S
  have hTne : T + 1 ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hQne hTne, Finsupp.le_def]
  intro q
  by_cases hq : q.Prime
  · by_cases hqmem : q ∈ Nat.primesLE S
    · have hdvd := h q hqmem
      have hle := (hq.pow_dvd_iff_le_factorization hTne).mp hdvd
      rw [Nat.factorization_lcmUpto S hq]
      exact hle
    · have hnotdvd : ¬ q ∣ Nat.lcmUpto S := by
        intro hdvd
        have hmem : q ∈ (Nat.lcmUpto S).primeFactors :=
          hq.mem_primeFactors hdvd hQne
        rw [Nat.primeFactors_lcmUpto S] at hmem
        exact hqmem hmem
      rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime (Nat.lcmUpto S) hq]
    exact Nat.zero_le _

theorem poolOracle_assembly
    {S N : ℕ} {c : ℕ → ℕ → ℝ} (hO : PoolOracle S N c)
    (hcost : totalCost S c < 2 - 1 / (Nat.lcmUpto S : ℝ)) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
      (∀ n ∈ B, n ≤ N) ∧
      (∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ))
        = (Nat.lcmUpto S : ℝ) - 1) := by
  classical
  obtain ⟨A, T, hA_mem, hA_adm, hT, hdiv, hcostA⟩ :=
    stageInvariant_primesLE hO
  have hQdvd : Nat.lcmUpto S ∣ T + 1 := by
    apply lcmUpto_dvd_of_prime_powers
    intro q hq
    exact hdiv q hq
  rcases hQdvd with ⟨m, hm⟩
  have hQpos : 0 < Nat.lcmUpto S := Nat.lcmUpto_pos S
  have hQne : Nat.lcmUpto S ≠ 0 := Nat.lcmUpto_ne_zero S
  have hQrealne : (Nat.lcmUpto S : ℝ) ≠ 0 := by exact_mod_cast hQne
  have hden_pos : ∀ x ∈ A, 0 < denom x := by
    intro x hx
    have ha := hA_adm x hx
    exact denom_pos ha.1 ha.2.2.1 ha.2.2.2.2.1
  have hden_dvd : ∀ x ∈ A, denom x ∣ Nat.lcmUpto S := by
    intro x hx
    have ha := hA_adm x hx
    exact denom_dvd_lcmUpto ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
      ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
  have hT_cast : (T : ℝ)
      = ∑ x ∈ A, (Nat.lcmUpto S : ℝ) / ((denom x : ℕ) : ℝ) := by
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
  have hdivT : (T : ℝ) / (Nat.lcmUpto S : ℝ)
      = ∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ) := by
    rw [hT_cast, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    have hdne : ((denom x : ℕ) : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.ne_of_gt (hden_pos x hx))
    field_simp [hQrealne, hdne]
  have hcost_total :
      (∑ x ∈ A, (1 : ℝ) / ((denom x : ℕ) : ℝ)) ≤ totalCost S c := by
    simpa [totalCost] using hcostA
  have hdivT_lt : (T : ℝ) / (Nat.lcmUpto S : ℝ)
      < 2 - 1 / (Nat.lcmUpto S : ℝ) :=
    lt_of_le_of_lt (by rw [hdivT]; exact hcost_total) hcost
  have hmul_cast : (T : ℝ) + 1 = (Nat.lcmUpto S : ℝ) * (m : ℝ) := by
    have hnat : T + 1 = Nat.lcmUpto S * m := hm
    exact_mod_cast hnat
  have hm_lt2 : (m : ℝ) < 2 := by
    calc
      (m : ℝ) = ((T : ℝ) + 1) / (Nat.lcmUpto S : ℝ) := by
        field_simp [hQrealne]
        linarith
      _ = (T : ℝ) / (Nat.lcmUpto S : ℝ) + 1 / (Nat.lcmUpto S : ℝ) := by ring
      _ < (2 - 1 / (Nat.lcmUpto S : ℝ)) + 1 / (Nat.lcmUpto S : ℝ) := by
        linarith
      _ = 2 := by ring
  have hm_lt2nat : m < 2 := by exact_mod_cast hm_lt2
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0] at hm
    simp at hm
  have hm1 : m = 1 := by omega
  have hT_eq : T = Nat.lcmUpto S - 1 := by
    rw [hm1] at hm
    omega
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
  have hsum_B : (∑ n ∈ B, Nat.lcmUpto S / n) = T := by
    rw [hT]
    unfold B
    rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
    apply Finset.sum_congr rfl
    intro x hx
    unfold qnumer
    rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    have ha := hA_adm x hx
    have hp2 : 2 ≤ x.1 := ha.1.two_le
    have hpow : x.1 ≤ x.1 ^ x.2.1 := by
      calc
        x.1 = x.1 ^ 1 := (pow_one x.1).symm
        _ ≤ x.1 ^ x.2.1 := by
          apply Nat.pow_le_pow_right
          · have := ha.1.pos
            omega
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
  · have hsum_nat : (∑ n ∈ B, Nat.lcmUpto S / n) = Nat.lcmUpto S - 1 := by
      rw [hsum_B, hT_eq]
    have hsum_real :
        (∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ)))
          = ∑ n ∈ B, ((Nat.lcmUpto S / n : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hdvd : n ∣ Nat.lcmUpto S := by
        rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
        exact hden_dvd x hx
      have hpos : 0 < n := by
        rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
        exact hden_pos x hx
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
      exact (Nat.cast_div hdvd hne).symm
    rw [hsum_real]
    have hcast_sum :
        (((∑ n ∈ B, Nat.lcmUpto S / n : ℕ) : ℕ) : ℝ)
          = ∑ n ∈ B, ((Nat.lcmUpto S / n : ℕ) : ℝ) :=
      map_sum (Nat.castRingHom ℝ) (fun n => Nat.lcmUpto S / n) B
    rw [← hcast_sum, hsum_nat]
    have hQ1 : 1 ≤ Nat.lcmUpto S := hQpos
    have hnat : Nat.lcmUpto S - 1 + 1 = Nat.lcmUpto S := Nat.sub_add_cancel hQ1
    have hcast : ((Nat.lcmUpto S - 1 : ℕ) : ℝ) = (Nat.lcmUpto S : ℝ) - 1 := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hnat
      push_cast at this
      linarith
    exact hcast

theorem structuredPoolAssembly_of_poolOracle
    {S : ℕ} (hS : log2Threshold ≤ S)
    {c : ℕ → ℕ → ℝ}
    (hO : PoolOracle S (S * Nat.floor (1000 * (Real.log (S : ℝ)) ^ (2 : ℕ))) c)
    (hcost : totalCost S c < 2 - 1 / (Nat.lcmUpto S : ℝ)) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 2 ≤ n) ∧
      (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
      (∀ n ∈ B, (n : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ)) ∧
      (∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ))
        = (Nat.lcmUpto S : ℝ) - 1) := by
  let W : ℕ := Nat.floor (1000 * (Real.log (S : ℝ)) ^ (2 : ℕ))
  have hWle : (W : ℝ) ≤ 1000 * (Real.log (S : ℝ)) ^ (2 : ℕ) :=
    Nat.floor_le (by positivity)
  have hNle : ((S * W : ℕ) : ℝ)
      ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ) := by
    calc
      ((S * W : ℕ) : ℝ) = (S : ℝ) * (W : ℝ) := by push_cast; ring
      _ ≤ (S : ℝ) * (1000 * (Real.log (S : ℝ)) ^ (2 : ℕ)) := by
        gcongr
      _ = 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ) := by ring
  obtain ⟨B, h2, hdvd, hle, hsum⟩ :=
    poolOracle_assembly (N := S * W) hO hcost
  refine ⟨B, h2, hdvd, ?_, hsum⟩
  intro n hn
  have hnle : (n : ℝ) ≤ ((S * W : ℕ) : ℝ) := by exact_mod_cast hle n hn
  exact hnle.trans hNle

end Erdos311AssemblyGlobal

/-! ## Final exact smooth-height wrapper -/

namespace Erdos311FinalAssembly

/-- Exact smooth-divisor reciprocal identity at height `N`. -/
def exactSmoothSum (S N : ℕ) : Prop :=
  ∃ A : Finset ℕ,
    (∀ n ∈ A, 1 ≤ n) ∧
    (∀ n ∈ A, n ∣ Nat.lcmUpto S) ∧
    (∀ n ∈ A, n ≤ N) ∧
    (∑ n ∈ A, (Nat.lcmUpto S : ℚ) / (n : ℚ)) = (Nat.lcmUpto S : ℚ) - 1

/-- Lane D exact minimal height `N_req(S)` for the smooth-divisor identity. -/
noncomputable def Nreq (S : ℕ) : ℕ :=
  sInf ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3})

lemma exactSmoothSum_mono {S N M : ℕ} (hNM : N ≤ M) (h : exactSmoothSum S N) :
    exactSmoothSum S M := by
  rcases h with ⟨A, hA1, hAdiv, hAle, hAsum⟩
  exact ⟨A, hA1, hAdiv, fun n hn => le_trans (hAle n hn) hNM, hAsum⟩

lemma Nreq_le_of_exactSmoothSum {S N : ℕ} (h : exactSmoothSum S N) : Nreq S ≤ N := by
  have hmem : N ∈ ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3}) := Or.inl h
  exact Nat.sInf_le hmem

/-- Compound height-bound hypothesis for the exact smooth-divisor identity. -/
def ExactSmoothHeightBound : Prop :=
  ∃ S0 C0 : ℝ,
    S0 = Real.exp 1000 ∧ C0 = 1000 ∧
    ∀ S : ℕ, S0 ≤ (S : ℝ) →
      (Nreq S : ℝ) ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2

end Erdos311FinalAssembly

open Erdos311FinalAssembly

theorem exactSmoothHeightBound_of_oracle
    (hOracle : ∀ S : ℕ, Nat.ceil (Real.exp 1000) ≤ S →
      ∃ c : ℕ → ℕ → ℝ,
        Erdos311AssemblyGlobal.PoolOracle S
          (S * Nat.floor (1000 * (Real.log (S : ℝ)) ^ 2)) c ∧
        Erdos311AssemblyGlobal.totalCost S c < (3 : ℝ) / 2) :
    ExactSmoothHeightBound := by
  refine ⟨Real.exp 1000, 1000, rfl, rfl, ?_⟩
  intro S hS
  have hSrealpos : (0 : ℝ) < (S : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos 1000) hS
  have hS2real : (2 : ℝ) ≤ (S : ℝ) := by
    have h := Real.add_one_le_exp 1000
    linarith
  have hS2 : 2 ≤ S := by exact_mod_cast hS2real
  have hthr : Erdos311AssemblyGlobal.log2Threshold ≤ S := by
    unfold Erdos311AssemblyGlobal.log2Threshold
    exact Nat.ceil_le.mpr hS
  obtain ⟨c, hO, hcost⟩ := hOracle S hthr
  have hcost2 : Erdos311AssemblyGlobal.totalCost S c
      < 2 - 1 / (Nat.lcmUpto S : ℝ) := by
    have h2dvd : 2 ∣ Nat.lcmUpto S := by
      unfold Nat.lcmUpto
      exact Finset.dvd_lcm (s := Finset.Icc 1 S) (f := id) (b := 2)
        (by simp [hS2])
    have hQpos : 0 < Nat.lcmUpto S := Nat.lcmUpto_pos S
    have hQ2 : (2 : ℝ) ≤ (Nat.lcmUpto S : ℝ) := by
      have : 2 ≤ Nat.lcmUpto S := Nat.le_of_dvd hQpos h2dvd
      exact_mod_cast this
    have hQposR : (0 : ℝ) < (Nat.lcmUpto S : ℝ) := by exact_mod_cast hQpos
    have hinv : (1 : ℝ) / (Nat.lcmUpto S : ℝ) ≤ 1 / 2 := by
      gcongr
    linarith
  obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ :=
    Erdos311AssemblyGlobal.structuredPoolAssembly_of_poolOracle hthr hO hcost2
  let N : ℕ := Nat.floor (1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2)
  have hBsumQ :
      (∑ n ∈ B, (Nat.lcmUpto S : ℚ) / (n : ℚ)) = (Nat.lcmUpto S : ℚ) - 1 := by
    apply (Rat.cast_injective (α := ℝ))
    rw [Rat.cast_sum]
    have hterm : ∀ n ∈ B,
        (((Nat.lcmUpto S : ℚ) / (n : ℚ) : ℚ) : ℝ)
          = (Nat.lcmUpto S : ℝ) / (n : ℝ) := by
      intro n hn
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rw [Finset.sum_congr rfl hterm]
    rw [Rat.cast_sub, Rat.cast_natCast, Rat.cast_one]
    exact hBsum
  have hExact : exactSmoothSum S N := by
    refine ⟨B, ?_, hBdiv, ?_, hBsumQ⟩
    · intro n hn
      have := hB2 n hn
      omega
    · intro n hn
      have hnreal : (n : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by
        simpa using hBle n hn
      exact Nat.le_floor hnreal
  have hNreq : Nreq S ≤ N := Nreq_le_of_exactSmoothSum hExact
  have hRnonneg : 0 ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by
    have hsnonneg : (0 : ℝ) ≤ (S : ℝ) := le_of_lt hSrealpos
    positivity
  have hNleR : (N : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 :=
    Nat.floor_le hRnonneg
  have hcast : (Nreq S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNreq
  calc
    (Nreq S : ℝ) ≤ (N : ℝ) := hcast
    _ ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := hNleR

/-! ## Bridge theorem: raw `hStruct` implies `ExactSmoothHeightBound` -/

theorem exactSmoothHeightBound_of_hStruct
    (hStruct : ∀ (Q p : ℕ) (r : ZMod p),
      256 ≤ Q → (∃ k, Q = 2 ^ k) → p.Prime → 3 ≤ p → Q * (2 * Q - 1) < p →
      (p : ℝ) ≤
        (∏ q ∈ (Finset.Icc 1 (2 * Q - 1)).filter Nat.Prime, (q : ℝ)) →
      ∃ D : Finset ℕ,
        (∀ d ∈ D, 1 ≤ d ∧ d ≤ Q * (2 * Q - 1)) ∧
        (∑ d ∈ D, ((d : ZMod p)⁻¹)) = r ∧
        (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) ≤ 4) :
    Erdos311FinalAssembly.ExactSmoothHeightBound := by
  apply exactSmoothHeightBound_of_oracle
  intro S hS
  have hSreal : Real.exp 1000 ≤ (S : ℝ) := by
    have h1 : Real.exp 1000 ≤ (Nat.ceil (Real.exp 1000) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp 1000) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  refine ⟨Erdos311DirectOracle.cost S, ?_, ?_⟩
  · have hPool := Erdos311DirectOracle.poolOracle_of_hStruct hStruct hSreal
    simpa only [Erdos311AssemblyGlobal.PoolOracle, Erdos311DirectOracle.PoolOracle,
      Erdos311DirectOracle.W] using hPool
  · have hCost := Erdos311DirectOracle.totalCost_lt_three_halves hSreal
    simpa only [Erdos311AssemblyGlobal.totalCost, Erdos311DirectOracle.totalCost,
      Erdos311AssemblyGlobal.primeCost, Erdos311DirectOracle.primeCost] using hCost

/- === appended frozen main Erdos311PhaseMix === -/

/-!
# Erdős 311: the phase-mixing / inverse-interval covering route

This file formalizes, with no unproved goals and only named hypotheses for the
remaining analytic/literature gaps, two conditional chains.

Historical / phase-mixing route:

  M1 (direct uniform L1 bound) + M2 (costed exact m=1 LC_tgt)
    -> inverse-interval C-cover
    -> CcoverToSmoothHypothesis
    -> smooth denominator covering with parameter eta
    -> delta(N) <= exp(-c N / (log N)^(3-eta)).

Direct structured-pool route (Lane D, REPORT §9.2-9.4):

  TailC0 (analytic hypothesis: theta(2Q) >= 1.3 Q for powers of two Q >= 64,
          and sum_{p<=S} (log p)^2/p <= 0.694 (log S)^2 for S >= exp 1000)
    + StructuredPoolAssembly (capped structured-pool digit assembly)
    -> SmoothDenominatorCoveringLog2: N_req(S) <= 1000 S (log S)^2
    -> SmoothDenominatorCovering3eta (eta = 1/2)
    -> delta(N) <= exp(-c N / (log N)^2).

Kept alongside it are the compound height hypothesis `ExactSmoothHeightBound`
(the earlier literal `Nreq` packaging, NOT the analytic `TailC0`), the
UI-based assembly `StructuredPoolAssemblyFromUI`, and the phase-mix route
`M1`/`M2`/`UniformInterval`. All named hypotheses remain unproved; in
particular `ExactSmoothHeightBound` must not be identified with `TailC0`.
The dyadic tail-count implication is kept as an auxiliary lemma; the
tail-count hypothesis itself was refuted by an exact counterexample
(p = 51229, m = 38, j = 33; first violation p = 33889).
-/

open Finset Filter Topology
open scoped Nat Topology

namespace Erdos311PhaseMix

/-- The nonzero elements of `ZMod p`, represented as a `Finset`. -/
noncomputable def Hp (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ : Finset (ZMod p)).erase 0

/-- The phase character `e_p(x) = exp(2 pi i x / p)`. -/
noncomputable def ep (p : ℕ) [NeZero p] (x : ZMod p) : ℂ := ZMod.stdAddChar x

/-- The exponential product `F_m(h) = prod_{k=1}^m (1 + e_p(h/k))`. -/
noncomputable def F (p m : ℕ) [NeZero p] (h : ZMod p) : ℂ :=
  ∏ k ∈ Finset.Icc 1 m, (1 + ep p (h * (k : ZMod p)⁻¹))

/-- Tail counts `N_p(j) = #{1 <= h <= p-1 : |F_m(h)| >= 2^j}`. -/
noncomputable def Np (p m j : ℕ) [NeZero p] : ℕ :=
  ((Hp p).filter (fun h => (2 : ℝ) ^ j ≤ ‖F p m h‖)).card

/-- The dyadic tail-count hypothesis (REFUTED for large primes; kept as an auxiliary
hypothesis only). -/
def Tailcount (p m : ℕ) [NeZero p] : Prop :=
  ∀ j ≤ m, (Np p m j : ℝ) ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ (m - j) / ((m : ℝ) + 1)

/-- The log-power threshold `m(p) = ceil(3.5 * log p)` used by the direct
uniform L1 hypothesis (graph node `rd_l1_direct_c35_clean`). -/
noncomputable def mOf (p : ℕ) : ℕ := Nat.ceil ((7 / 2 : ℝ) * Real.log (p : ℝ))

/-- `M1`: uniform direct L1 phase-mixing hypothesis, matching graph node
`rd_l1_direct_c35_clean`: for every prime `p >= 11`, with
`m = ceil(3.5 log p)`, one has `sum_{h=1}^{p-1} |F_m(h)| < 2^m`.
This is a named hypothesis, not a theorem. -/
def M1 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 11 ≤ p →
    ∑ h ∈ Hp p, ‖F p (mOf p) h‖ < (2 : ℝ) ^ (mOf p)

/-- The direct uniform L1 hypothesis along the surviving phase-mixing route.
It is exactly `M1` (stated for primes `p >= 11`; the small primes `2,3,5,7`
are handled by trivial subset-sum covers, see `small_prime_mOf_ge`). -/
def RDPhaseL1C35 : Prop := M1

/-- Sum of the inverses of a finset of indices in `ZMod p`. -/
def subsetSum (p : ℕ) (K : Finset ℕ) : ZMod p :=
  ∑ k ∈ K, (k : ZMod p)⁻¹

/-- Number of subsets of `{1,...,m}` whose inverse-sum is `a` in `ZMod p`. -/
noncomputable def coverCount (p m : ℕ) (a : ZMod p) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter (fun K => subsetSum p K = a)).card

/-- The inverse interval `{1^{-1},...,m^{-1}}` as a finset of `ZMod p`. -/
noncomputable def invInterval (p m : ℕ) : Finset (ZMod p) :=
  Finset.image (fun k : ℕ => (k : ZMod p)⁻¹) (Finset.Icc 1 m)

/-- The inverse-interval subset-sum cover property. -/
def SubsetSumCover (p m : ℕ) : Prop :=
  ∀ a : ZMod p, ∃ T ⊆ invInterval p m, ∑ t ∈ T, t = a

/-- Uniform inverse-interval C-cover property along the surviving route
(including the trivial small primes `2,3,5,7`). -/
def InverseIntervalCover : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → SubsetSumCover p (mOf p)

/-- Prime-power exponent `e_p(S) = floor(log_p S)` (the exponent of `p` in
`lcm(1,...,S)`). -/
def eP (S p : ℕ) : ℕ := Nat.log p S

/-- Budget `N / p^a` at prime-power level `a`. -/
def budgetAt (N p a : ℕ) : ℕ := N / p ^ a

/-- Top-level budget `B_p(N) = N / p^{e_p(S)}`. -/
def Bp (N S p : ℕ) : ℕ := budgetAt N p (eP S p)

/-- Admissible cofactor for the digit-assembly / costed exact `m=1` bridge:
`k >= 1`, `k | lcm(1,...,S)`, every prime factor of `k` is `< p`, and
`k <= N / p^a`. -/
def admissibleCofactor (S N p a k : ℕ) : Prop :=
  1 ≤ k ∧ k ∣ Nat.lcmUpto S ∧
    (∀ q : ℕ, q.Prime → q ∣ k → q < p) ∧
    k ≤ budgetAt N p a

/-- Local residue feasibility at height `N` and scale `S`: at every prime
`p <= S` and every level `1 <= a <= e_p(S)`, the admissible cofactor budget
`N / p^a` already supports subset-sum coverage of all residues mod `p`. -/
def LocalResidueFeasible (N S : ℕ) : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → p ≤ S →
    ∀ a ∈ Finset.Icc 1 (eP S p), SubsetSumCover p (budgetAt N p a)

/-- One scale of the costed exact `m=1` `LC_tgt` hypothesis `M2`: at height
`N = floor(C0 * S * (log S)^(3-eta))`, given local residue feasibility,
there is a finite set `A` of positive integers `n = p^a k | lcm(1,...,S)`
with admissible cofactors, harmonic cost `< 2 - 1/lcm(1,...,S)`, and the
exact identity `sum_{n in A} lcm(1,...,S)/n = lcm(1,...,S) - 1`. -/
def CostedExactM1LCTgtAt (C0 eta : ℝ) (S : ℕ) : Prop :=
  let N := Nat.floor (C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta))
  LocalResidueFeasible N S →
    ∃ A : Finset ℕ,
      (∀ n ∈ A, ∃ p a k : ℕ,
        p.Prime ∧ p ≤ S ∧ 1 ≤ a ∧ a ≤ eP S p ∧
        admissibleCofactor S N p a k ∧ n = p ^ a * k) ∧
      (∀ n ∈ A, (n : ℝ) ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta)) ∧
      (∑ n ∈ A, (1 : ℝ) / (n : ℝ) < 2 - 1 / (Nat.lcmUpto S : ℝ)) ∧
      (∑ n ∈ A, (Nat.lcmUpto S : ℝ) / (n : ℝ) = (Nat.lcmUpto S : ℝ) - 1)

/-- `M2`: costed exact `m=1` `LC_tgt` hypothesis (graph node
`rd_m2_costed_lc_tgt`): some absolute constants `C0 > 0` and `0 < eta < 1`
work for all sufficiently large scales `S`, with height
`N = C0 * S * (log S)^(3-eta)` and budgets `N / p^a`. -/
def M2 : Prop :=
  ∃ (C0 eta : ℝ), 0 < C0 ∧ 0 < eta ∧ eta < 1 ∧
    ∃ S0 : ℕ, ∀ S : ℕ, S0 ≤ S → CostedExactM1LCTgtAt C0 eta S

/- ## Elementary dyadic layer cake -/

/-- Pointwise dyadic layer-cake inequality. -/
lemma layer_cake_pointwise (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (2 : ℝ) ^ m) :
    x ≤ 1 + ∑ j ∈ Finset.range (m + 1),
      (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) := by
  induction m generalizing x with
  | zero =>
      have hx1 : x ≤ 1 := by simpa using hx
      have hsum0 : (∑ j ∈ Finset.range (0 + 1),
          (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0)) =
          (if (1 : ℝ) ≤ x then 1 else 0) := by norm_num
      rw [hsum0]
      split_ifs <;> linarith
  | succ m ih =>
      by_cases hle : x ≤ (2 : ℝ) ^ m
      · have h1 := ih hx0 hle
        have hle_sum : ∑ j ∈ Finset.range (m + 1),
              (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) ≤
            ∑ j ∈ Finset.range (m + 1 + 1),
              (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro a ha
            simp only [Finset.mem_range] at ha ⊢
            omega
          · intro a _ _
            split_ifs <;> positivity
        linarith
      · have hgt : (2 : ℝ) ^ m < x := lt_of_not_ge hle
        have hx2 : x ≤ (2 : ℝ) ^ (m + 1) := by simpa [pow_succ] using hx
        have hall : ∀ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j ≤ x := by
          intro j hj
          have hjle : j ≤ m := by simpa using Finset.mem_range.mp hj
          exact le_trans (pow_le_pow_right₀ (by norm_num) hjle) hgt.le
        have hsum_eq : ∑ j ∈ Finset.range (m + 1),
              (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) =
            ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp [hall j hj]
        have hgeom : ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (m + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          norm_num
        have hrange_le : ∑ j ∈ Finset.range (m + 1),
              (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) ≤
            ∑ j ∈ Finset.range (m + 1 + 1),
              (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x then 1 else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro a ha
            simp only [Finset.mem_range] at ha ⊢
            omega
          · intro a _ _
            split_ifs <;> positivity
        rw [hsum_eq, hgeom] at hrange_le
        linarith

/-- Layer-cake bound for a finite sum of nonnegative reals bounded by `2^m`. -/
lemma layer_cake_sum {α : Type*} (s : Finset α) (x : α → ℝ) (m : ℕ)
    (hx0 : ∀ a ∈ s, 0 ≤ x a) (hxB : ∀ a ∈ s, x a ≤ (2 : ℝ) ^ m) :
    ∑ a ∈ s, x a ≤ (s.card : ℝ) +
      ∑ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * ((s.filter (fun a => (2 : ℝ) ^ j ≤ x a)).card : ℝ) := by
  have hpoint : ∀ a ∈ s, x a ≤ 1 + ∑ j ∈ Finset.range (m + 1),
      (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x a then 1 else 0) := by
    intro a ha
    exact layer_cake_pointwise m (hx0 a ha) (hxB a ha)
  calc
    ∑ a ∈ s, x a ≤ ∑ a ∈ s, (1 + ∑ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x a then 1 else 0)) :=
      Finset.sum_le_sum hpoint
    _ = ∑ a ∈ s, (1 : ℝ) + ∑ a ∈ s, ∑ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x a then 1 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (s.card : ℝ) + ∑ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * ((s.filter (fun a => (2 : ℝ) ^ j ≤ x a)).card : ℝ) := by
      have hones : ∑ a ∈ s, (1 : ℝ) = (s.card : ℝ) := by simp
      rw [← hones]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hcard : ∑ a ∈ s, (if (2 : ℝ) ^ j ≤ x a then (1 : ℝ) else 0) =
          ((s.filter (fun a => (2 : ℝ) ^ j ≤ x a)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        ∑ a ∈ s, (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ x a then 1 else 0)
            = (2 : ℝ) ^ j * ∑ a ∈ s, (if (2 : ℝ) ^ j ≤ x a then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
        _ = (2 : ℝ) ^ j * ((s.filter (fun a => (2 : ℝ) ^ j ≤ x a)).card : ℝ) := by
              rw [hcard]

/- ## L1 estimate from tail counts (auxiliary, hypothesis REFUTED) -/

lemma norm_ep (p : ℕ) [NeZero p] (x : ZMod p) : ‖ep p x‖ = 1 := by
  rw [ep, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma card_Hp (p : ℕ) [NeZero p] : (Hp p).card = p - 1 := by
  unfold Hp
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [ZMod.card p]

lemma norm_F_le (p m : ℕ) [NeZero p] (h : ZMod p) : ‖F p m h‖ ≤ (2 : ℝ) ^ m := by
  rw [F, norm_prod]
  calc
    ∏ k ∈ Finset.Icc 1 m, ‖1 + ep p (h * (k : ZMod p)⁻¹)‖
        ≤ ∏ k ∈ Finset.Icc 1 m, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun k _ => by positivity) ?_
          intro k _
          calc
            ‖1 + ep p (h * (k : ZMod p)⁻¹)‖
                ≤ ‖(1 : ℂ)‖ + ‖ep p (h * (k : ZMod p)⁻¹)‖ := norm_add_le _ _
            _ = 2 := by rw [norm_one, norm_ep]; norm_num
    _ = (2 : ℝ) ^ m := by
          rw [Finset.prod_const, Nat.card_Icc]
          simp

lemma F_zero (p m : ℕ) [NeZero p] : F p m 0 = (2 : ℂ) ^ m := by
  unfold F ep
  have h : ∀ k ∈ Finset.Icc 1 m,
      (1 + ZMod.stdAddChar ((0 : ZMod p) * (k : ZMod p)⁻¹)) = (2 : ℂ) := by
    intro k _
    simp
    norm_num
  calc
    ∏ k ∈ Finset.Icc 1 m, (1 + ZMod.stdAddChar ((0 : ZMod p) * (k : ZMod p)⁻¹))
        = ∏ _k ∈ Finset.Icc 1 m, (2 : ℂ) := Finset.prod_congr rfl h
    _ = (2 : ℂ) ^ m := by
          rw [Finset.prod_const, Nat.card_Icc]
          simp

/-- The dyadic layer-cake consequence of the (refuted) tail-count hypothesis. -/
theorem l1_of_tailcount (p m : ℕ) [NeZero p] (hp2 : 2 ≤ p)
    (hTail : Tailcount p m) (hdom : (p : ℝ) - 1 < (2 / 5 : ℝ) * (2 : ℝ) ^ m) :
    ∑ h ∈ Hp p, ‖F p m h‖ < (2 : ℝ) ^ m := by
  classical
  have hlayer := layer_cake_sum (Hp p) (fun h => ‖F p m h‖) m
    (fun h _ => norm_nonneg _) (fun h _ => norm_F_le p m h)
  have hcard : ((Hp p).card : ℝ) = (p : ℝ) - 1 := by
    rw [card_Hp p]
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1]
    norm_num
  have hsumj : ∑ j ∈ Finset.range (m + 1),
      (2 : ℝ) ^ j * (((Hp p).filter (fun h => (2 : ℝ) ^ j ≤ ‖F p m h‖)).card : ℝ)
      ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ m := by
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (2 : ℝ) ^ j * (((Hp p).filter (fun h => (2 : ℝ) ^ j ≤ ‖F p m h‖)).card : ℝ)
          ≤ (3 / 5 : ℝ) * (2 : ℝ) ^ m / ((m : ℝ) + 1) := by
      intro j hj
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hN := hTail j hjle
      have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (m - j) = (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      calc
        (2 : ℝ) ^ j * (((Hp p).filter (fun h => (2 : ℝ) ^ j ≤ ‖F p m h‖)).card : ℝ)
            = (2 : ℝ) ^ j * (Np p m j : ℝ) := rfl
        _ ≤ (2 : ℝ) ^ j * ((3 / 5 : ℝ) * (2 : ℝ) ^ (m - j) / ((m : ℝ) + 1)) := by
              gcongr
        _ = (3 / 5 : ℝ) * (2 : ℝ) ^ m / ((m : ℝ) + 1) := by
              calc
                (2 : ℝ) ^ j * ((3 / 5 : ℝ) * (2 : ℝ) ^ (m - j) / ((m : ℝ) + 1))
                    = ((3 / 5 : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ (m - j))) / ((m : ℝ) + 1) := by
                      ring
                _ = (3 / 5 : ℝ) * (2 : ℝ) ^ m / ((m : ℝ) + 1) := by rw [hpow]
    calc
      ∑ j ∈ Finset.range (m + 1),
          (2 : ℝ) ^ j * (((Hp p).filter (fun h => (2 : ℝ) ^ j ≤ ‖F p m h‖)).card : ℝ)
          ≤ ∑ j ∈ Finset.range (m + 1),
              (3 / 5 : ℝ) * (2 : ℝ) ^ m / ((m : ℝ) + 1) := Finset.sum_le_sum hterm
      _ = (((m + 1 : ℕ) : ℝ) * ((3 / 5 : ℝ) * (2 : ℝ) ^ m / ((m : ℝ) + 1))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (3 / 5 : ℝ) * (2 : ℝ) ^ m := by
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            push_cast
            field_simp [hm1]
  linarith

/- ## Fourier subset-sum coverage -/

lemma stdAddChar_prod_sum (p : ℕ) [NeZero p] (K : Finset ℕ) (g : ℕ → ZMod p) :
    ∏ k ∈ K, ZMod.stdAddChar (g k) = ZMod.stdAddChar (∑ k ∈ K, g k) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih]

lemma F_eq_sum_powerset (p m : ℕ) [NeZero p] (h : ZMod p) :
    F p m h = ∑ K ∈ (Finset.Icc 1 m).powerset,
      ZMod.stdAddChar (h * subsetSum p K) := by
  unfold F ep
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl ?_
  intro K hK
  rw [stdAddChar_prod_sum]
  congr 1
  unfold subsetSum
  rw [Finset.mul_sum]

/-- Fourier identity relating the exponential product to the cover count. -/
theorem fourier_cover_identity (p m : ℕ) [NeZero p] (a : ZMod p) :
    ∑ h : ZMod p, ep p (-(a * h)) * F p m h = (p : ℂ) * (coverCount p m a : ℂ) := by
  classical
  calc
    ∑ h : ZMod p, ep p (-(a * h)) * F p m h
        = ∑ h : ZMod p, ∑ K ∈ (Finset.Icc 1 m).powerset,
            ZMod.stdAddChar (-(a * h)) * ZMod.stdAddChar (h * subsetSum p K) := by
          refine Finset.sum_congr rfl ?_
          intro h _
          rw [ep, F_eq_sum_powerset, Finset.mul_sum]
    _ = ∑ K ∈ (Finset.Icc 1 m).powerset, ∑ h : ZMod p,
            ZMod.stdAddChar (-(a * h)) * ZMod.stdAddChar (h * subsetSum p K) := by
          rw [Finset.sum_comm]
    _ = ∑ K ∈ (Finset.Icc 1 m).powerset,
          (if subsetSum p K = a then (p : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro K hK
          have hcomb : ∀ h : ZMod p,
              ZMod.stdAddChar (-(a * h)) * ZMod.stdAddChar (h * subsetSum p K)
                = ZMod.stdAddChar (h * (subsetSum p K - a)) := by
            intro h
            rw [← AddChar.map_add_eq_mul]
            congr 1
            ring
          simp_rw [hcomb]
          rw [AddChar.sum_mulShift (subsetSum p K - a) (ZMod.isPrimitive_stdAddChar p)]
          simp [sub_eq_zero, ZMod.card p]
    _ = (p : ℂ) * (coverCount p m a : ℂ) := by
          have hsum : ∑ K ∈ (Finset.Icc 1 m).powerset,
              (if subsetSum p K = a then (p : ℂ) else 0)
              = (p : ℂ) * (coverCount p m a : ℂ) := by
            rw [← Finset.sum_filter]
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            rfl
          exact hsum

/-- If the L1 norm is below `2^m`, some subset of `{1,...,m}` has inverse-sum `a`. -/
lemma coverCount_pos_of_l1 (p m : ℕ) [NeZero p] (a : ZMod p)
    (hL1 : ∑ h ∈ Hp p, ‖F p m h‖ < (2 : ℝ) ^ m) :
    1 ≤ coverCount p m a := by
  classical
  set R : ℂ := ∑ h ∈ Hp p, ep p (-(a * h)) * F p m h with hRdef
  have hsplit : ∑ h : ZMod p, ep p (-(a * h)) * F p m h = F p m 0 + R := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun h => ep p (-(a * h)) * F p m h) (Finset.mem_univ (0 : ZMod p))
    rw [← h]
    have h0 : ep p (-(a * 0)) * F p m 0 = F p m 0 := by
      rw [mul_zero, neg_zero, ep]
      simp
    rw [h0]
    rfl
  have hRbound : ‖R‖ < (2 : ℝ) ^ m := by
    calc
      ‖R‖ ≤ ∑ h ∈ Hp p, ‖ep p (-(a * h)) * F p m h‖ := by
            exact norm_sum_le (Hp p) (fun h => ep p (-(a * h)) * F p m h)
      _ = ∑ h ∈ Hp p, ‖F p m h‖ := by
            refine Finset.sum_congr rfl ?_
            intro h _
            rw [norm_mul, norm_ep, one_mul]
      _ < (2 : ℝ) ^ m := hL1
  have hid : (p : ℂ) * (coverCount p m a : ℂ) = (2 : ℂ) ^ m + R := by
    rw [← fourier_cover_identity p m a]
    rw [hsplit, F_zero]
  by_contra hlt
  have hcardzero : coverCount p m a = 0 := by omega
  rw [hcardzero] at hid
  simp only [Nat.cast_zero, mul_zero] at hid
  have h2eq : (2 : ℂ) ^ m = -R := by
    exact eq_neg_iff_add_eq_zero.mpr hid.symm
  have hnorm2 : (2 : ℝ) ^ m = ‖(2 : ℂ) ^ m‖ := by
    rw [norm_pow]
    norm_num
  have : (2 : ℝ) ^ m < (2 : ℝ) ^ m := by
    calc
      (2 : ℝ) ^ m = ‖(2 : ℂ) ^ m‖ := hnorm2
      _ = ‖-R‖ := by rw [h2eq]
      _ = ‖R‖ := norm_neg R
      _ < (2 : ℝ) ^ m := hRbound
  exact lt_irrefl _ this

/-- If the L1 norm is below `2^m`, every residue is a subset sum of the inverse
interval (in the `m < p` regime, where indices and inverse residues match bijectively). -/
theorem subsetSumCover_of_l1 (p m : ℕ) [NeZero p] (hp : p.Prime) (hm : m < p)
    (hL1 : ∑ h ∈ Hp p, ‖F p m h‖ < (2 : ℝ) ^ m) :
    SubsetSumCover p m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro a
  have hpos := coverCount_pos_of_l1 p m a hL1
  have hne : ((Finset.Icc 1 m).powerset.filter (fun K => subsetSum p K = a)).Nonempty := by
    rw [← Finset.card_pos]
    exact hpos
  rcases hne with ⟨K, hKmem⟩
  have hKfilt := Finset.mem_filter.mp hKmem
  have hKsub : K ⊆ Finset.Icc 1 m := Finset.mem_powerset.mp hKfilt.1
  have hKsum : subsetSum p K = a := hKfilt.2
  let T : Finset (ZMod p) := K.image (fun k : ℕ => (k : ZMod p)⁻¹)
  have hTsub : T ⊆ invInterval p m := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨k, hkK, rfl⟩
    exact Finset.mem_image.mpr ⟨k, hKsub hkK, rfl⟩
  have h_inj : ∀ k1 ∈ K, ∀ k2 ∈ K,
      (k1 : ZMod p)⁻¹ = (k2 : ZMod p)⁻¹ → k1 = k2 := by
    intro k1 hk1 k2 hk2 hEq
    have hk1I := Finset.mem_Icc.mp (hKsub hk1)
    have hk2I := Finset.mem_Icc.mp (hKsub hk2)
    have hlt1 : k1 < p := lt_of_le_of_lt hk1I.2 hm
    have hlt2 : k2 < p := lt_of_le_of_lt hk2I.2 hm
    have hinv : (k1 : ZMod p) = (k2 : ZMod p) := by
      have hcong := congrArg Inv.inv hEq
      simpa [inv_inv] using hcong
    have hval := congrArg ZMod.val hinv
    simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using hval
  have hTsum : ∑ t ∈ T, t = ∑ k ∈ K, (k : ZMod p)⁻¹ := by
    rw [Finset.sum_image h_inj]
  refine ⟨T, hTsub, ?_⟩
  calc
    ∑ t ∈ T, t = ∑ k ∈ K, (k : ZMod p)⁻¹ := hTsum
    _ = subsetSum p K := rfl
    _ = a := hKsum

/-- Trivial cover when `m >= p - 1` (covers the small primes `3,5,7` and the
domain `p <= m` regime). -/
theorem subsetSumCover_trivial (p m : ℕ) [NeZero p] (hp : p.Prime) (hm : p - 1 ≤ m) :
    SubsetSumCover p m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  intro a
  by_cases ha : a = 0
  · refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp [ha]
  · have hainv : a⁻¹ ≠ 0 := inv_ne_zero ha
    let k : ℕ := (a⁻¹).val
    have hkpos : 1 ≤ k := by
      have hk0 : k ≠ 0 := by
        intro hk
        apply hainv
        rw [← ZMod.val_eq_zero]
        exact hk
      omega
    have hklt : k < p := ZMod.val_lt (a⁻¹)
    have hkIcc : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hkpos, by omega⟩
    have hkval : (k : ZMod p) = a⁻¹ := by
      dsimp [k]
      exact ZMod.natCast_zmod_val (a⁻¹)
    have hkinv : (k : ZMod p)⁻¹ = a := by
      rw [hkval, inv_inv]
    have hmem : a ∈ invInterval p m := by
      exact Finset.mem_image.mpr ⟨k, hkIcc, hkinv⟩
    refine ⟨{a}, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact hmem
    · simp

/- ## Elementary arithmetic for the `M1`/`M2` bridge -/

/-- `3.5 log n ≤ n - 1` for every integer `n ≥ 11`. -/
lemma three_half_log_le_pred : ∀ n : ℕ, 11 ≤ n →
    (7 / 2 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) - 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      have h11 : Real.log (11 : ℝ) ≤ Real.log (12 : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have h12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
        have h12eq : (12 : ℝ) = 3 * 2 ^ 2 := by norm_num
        rw [h12eq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      have h2 := Real.log_two_lt_d9
      have h3 := Real.log_three_lt_d9
      linarith
  | succ n hn ih =>
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hratio : Real.log ((n + 1 : ℕ) : ℝ) =
          Real.log (n : ℝ) + Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
        rw [← Real.log_mul hnpos.ne' (by positivity)]
        congr 1
        field_simp [hnpos.ne']
        norm_num
      have hlogratio : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          field_simp [hnpos.ne']
          ring
        rwa [hsub] at h
      have hn11 : (11 : ℝ) ≤ n := by exact_mod_cast hn
      have hcoef : (7 / 2 : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hnpos]
        linarith
      calc
        (7 / 2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
            = (7 / 2 : ℝ) * Real.log (n : ℝ) +
                (7 / 2 : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
              rw [hratio, mul_add]
        _ ≤ ((n : ℝ) - 1) + (7 / 2 : ℝ) * (1 / (n : ℝ)) := by
              gcongr
        _ ≤ ((n : ℝ) - 1) + 1 := by linarith
        _ = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring

/-- For `p ≥ 11` the threshold `m = ceil(3.5 log p)` satisfies `m < p`
(the `p > m` domain needed by the inverse-interval lemma). -/
lemma mOf_lt_of_eleven {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) : mOf p < p := by
  have h := three_half_log_le_pred p h11
  have hpc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ p)]
    norm_num
  have hle : mOf p ≤ p - 1 := by
    unfold mOf
    exact Nat.ceil_le.mpr (by rw [hpc]; exact h)
  have hp2 : 2 ≤ p := hp.two_le
  omega

/-- Domain split at the base cases: for every prime `p ≤ 10`, the threshold
satisfies `p - 1 ≤ m`, so the trivial cover applies. -/
lemma small_prime_mOf_ge (p : ℕ) (hp : p.Prime) (hp10 : p ≤ 10) :
    p - 1 ≤ mOf p := by
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have hp2 : 2 ≤ p := hp.two_le
    have h4 : p ≠ 4 := by
      intro h; subst p; exact absurd hp (by decide)
    have h6 : p ≠ 6 := by
      intro h; subst p; exact absurd hp (by decide)
    have h8 : p ≠ 8 := by
      intro h; subst p; exact absurd hp (by decide)
    have h9 : p ≠ 9 := by
      intro h; subst p; exact absurd hp (by decide)
    have h10 : p ≠ 10 := by
      intro h; subst p; exact absurd hp (by decide)
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hpos : 0 < mOf 2 := by
      unfold mOf
      exact Nat.ceil_pos.mpr (by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        positivity)
    omega
  · have hx : ((1 : ℕ) : ℝ) < (7 / 2 : ℝ) * Real.log ((3 : ℕ) : ℝ) := by
      push_cast
      have h3 := Real.log_three_gt_d9
      linarith
    have : 1 < mOf 3 := by
      unfold mOf
      exact Nat.lt_ceil.mpr hx
    omega
  · have h3 := Real.log_three_gt_d9
    have hlog5 : Real.log (3 : ℝ) ≤ Real.log (5 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hx : ((3 : ℕ) : ℝ) < (7 / 2 : ℝ) * Real.log ((5 : ℕ) : ℝ) := by
      have h3r : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
      have h5r : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
      rw [h3r, h5r]
      linarith
    have : 3 < mOf 5 := by
      unfold mOf
      exact Nat.lt_ceil.mpr hx
    omega
  · have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlog7 : Real.log (6 : ℝ) ≤ Real.log (7 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have hx : ((5 : ℕ) : ℝ) < (7 / 2 : ℝ) * Real.log ((7 : ℕ) : ℝ) := by
      have h5r : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
      have h7r : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
      rw [h5r, h7r]
      linarith
    have : 5 < mOf 7 := by
      unfold mOf
      exact Nat.lt_ceil.mpr hx
    omega

/-- Budget comparison: once `S ≥ ceil(exp(max 1 (10/C0)))`, the level budget
`N / p^a` at `N = floor(C0 * S * (log S)^(3-eta))` is at least `mOf p`,
so `M1`'s inverse interval fits inside the admissible cofactor budget. -/
lemma budgetAt_ge_mOf
    {C0 eta : ℝ} (hC0 : 0 < C0) (h1 : eta < 1)
    {S p a : ℕ} (hp : p.Prime) (hpS : p ≤ S)
    (hS : Nat.ceil (Real.exp (max 1 (10 / C0))) ≤ S)
    (_ha1 : 1 ≤ a) (haep : a ≤ eP S p) :
    mOf p ≤ budgetAt (Nat.floor (C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta))) p a := by
  let B : ℝ := max 1 (10 / C0)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB10 : 10 / C0 ≤ B := le_max_right _ _
  have hExp : Real.exp B ≤ (S : ℝ) := by
    have := (Nat.ceil_le.mp hS)
    exact_mod_cast this
  have hlogS : B ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos B) hExp
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ Real.log (S : ℝ) := by linarith
  have hL10 : 10 / C0 ≤ Real.log (S : ℝ) := by linarith
  have hSpos : 0 < (S : ℝ) := by
    have hExp_pos : 0 < Real.exp B := Real.exp_pos B
    linarith
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpS_real : (p : ℝ) ≤ (S : ℝ) := by exact_mod_cast hpS
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (S : ℝ) :=
    Real.log_le_log hp_pos hpS_real
  have hceil_lt : (mOf p : ℝ) < (7 / 2 : ℝ) * Real.log (p : ℝ) + 1 := by
    unfold mOf
    exact Nat.ceil_lt_add_one (by positivity)
  have hm_le : (mOf p : ℝ) ≤ 5 * Real.log (S : ℝ) := by
    nlinarith
  have hpa_le_S : p ^ a ≤ S := by
    have h1' : p ^ a ≤ p ^ eP S p := Nat.pow_le_pow_right (by omega : p > 0) haep
    have h2' : p ^ eP S p ≤ S := by
      unfold eP
      exact Nat.pow_log_le_self p (by omega : S ≠ 0)
    exact h1'.trans h2'
  have hpa_le_Sp : (p ^ a : ℝ) ≤ (S : ℝ) := by exact_mod_cast hpa_le_S
  have hprod_le : ((mOf p * p ^ a : ℕ) : ℝ) ≤
      5 * Real.log (S : ℝ) * (S : ℝ) := by
    have hm0 : (0 : ℝ) ≤ (mOf p : ℝ) := by positivity
    have hpa0 : (0 : ℝ) ≤ (p ^ a : ℝ) := by positivity
    have : ((mOf p * p ^ a : ℕ) : ℝ) = (mOf p : ℝ) * (p ^ a : ℝ) := by push_cast; ring
    rw [this]
    have hL0 : 0 ≤ Real.log (S : ℝ) := by linarith
    have : (mOf p : ℝ) * (p ^ a : ℝ) ≤
        (5 * Real.log (S : ℝ)) * (S : ℝ) := by
      exact mul_le_mul hm_le hpa_le_Sp hpa0 (by positivity)
    nlinarith
  have hC0L10 : 10 ≤ C0 * Real.log (S : ℝ) := by
    have hmul : C0 * (10 / C0) = 10 := by field_simp [hC0.ne']
    nlinarith
  have hLrpow : (Real.log (S : ℝ)) ^ (2 : ℝ) ≤
      (Real.log (S : ℝ)) ^ (3 - eta) := by
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLsq_eq : (Real.log (S : ℝ)) ^ (2 : ℝ) = (Real.log (S : ℝ)) ^ 2 := by
    rw [Real.rpow_two]
  have hbig : 5 * Real.log (S : ℝ) * (S : ℝ) ≤
      C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta) := by
    have hLnonneg : 0 ≤ Real.log (S : ℝ) := by linarith
    have hsq_le : (Real.log (S : ℝ)) ^ 2 ≤
        (Real.log (S : ℝ)) ^ (3 - eta) := by
      rw [← hLsq_eq]
      exact hLrpow
    have h1' : 5 * Real.log (S : ℝ) * (S : ℝ) ≤
        (C0 * Real.log (S : ℝ)) * Real.log (S : ℝ) * (S : ℝ) := by
      have h10 : 5 * Real.log (S : ℝ) ≤ (C0 * Real.log (S : ℝ)) * Real.log (S : ℝ) := by
        have := mul_le_mul_of_nonneg_left hL1 hC0.le
        nlinarith
      exact mul_le_mul_of_nonneg_right h10 (by positivity)
    have h2' : (C0 * Real.log (S : ℝ)) * Real.log (S : ℝ) * (S : ℝ) =
        C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by ring
    have h3' : C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 ≤
        C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta) := by
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith
  have hprod_le_x : ((mOf p * p ^ a : ℕ) : ℝ) ≤
      C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta) :=
    hprod_le.trans hbig
  have hprod_le_floor : mOf p * p ^ a ≤
      Nat.floor (C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta)) :=
    Nat.le_floor hprod_le_x
  have hpowpos : 0 < p ^ a := pow_pos (by omega : 0 < p) a
  exact (Nat.le_div_iff_mul_le hpowpos).mpr hprod_le_floor

/-- Monotonicity of the inverse-interval subset-sum cover in `m`. -/
lemma subsetSumCover_mono (p m M : ℕ) (hmM : m ≤ M) (h : SubsetSumCover p m) :
    SubsetSumCover p M := by
  intro a
  rcases h a with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro t ht
  rcases Finset.mem_image.mp (hTsub ht) with ⟨k, hk, rfl⟩
  have hkIcc := Finset.mem_Icc.mp hk
  exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkIcc.1, hkIcc.2.trans hmM⟩, rfl⟩

/-- Conversion from the lcm-rescaled exact identity to the harmonic identity. -/
lemma sum_inv_of_sum_Q_div {S : ℕ} {A : Finset ℕ} (hQ : 0 < (Nat.lcmUpto S : ℝ))
    (hpos : ∀ n ∈ A, 0 < (n : ℝ))
    (hsum : ∑ n ∈ A, (Nat.lcmUpto S : ℝ) / (n : ℝ) = (Nat.lcmUpto S : ℝ) - 1) :
    ∑ n ∈ A, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ) := by
  have hQne : (Nat.lcmUpto S : ℝ) ≠ 0 := ne_of_gt hQ
  have hmul : (Nat.lcmUpto S : ℝ) * (∑ n ∈ A, (1 : ℝ) / (n : ℝ)) =
      (Nat.lcmUpto S : ℝ) * (1 - 1 / (Nat.lcmUpto S : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ A, (Nat.lcmUpto S : ℝ) * ((1 : ℝ) / (n : ℝ)) =
        (Nat.lcmUpto S : ℝ) / (n : ℝ) := by
      intro n hn
      field_simp [(hpos n hn).ne']
    calc
      ∑ n ∈ A, (Nat.lcmUpto S : ℝ) * ((1 : ℝ) / (n : ℝ))
          = ∑ n ∈ A, (Nat.lcmUpto S : ℝ) / (n : ℝ) := by
            exact Finset.sum_congr rfl hterm
      _ = (Nat.lcmUpto S : ℝ) - 1 := hsum
      _ = (Nat.lcmUpto S : ℝ) * (1 - 1 / (Nat.lcmUpto S : ℝ)) := by
            field_simp [hQne]
  exact mul_left_cancel₀ hQne hmul

/-- An admissible cofactor together with a prime-power level `a ≤ e_p(S)`
produces a divisor `p^a * k` of `lcm(1,...,S)`. -/
lemma dvd_lcmUpto_of_admissible {S N p a k : ℕ} (hp : p.Prime) (hpS : p ≤ S)
    (haep : a ≤ eP S p) (h : admissibleCofactor S N p a k) :
    p ^ a * k ∣ Nat.lcmUpto S ∧ 1 ≤ p ^ a * k := by
  rcases h with ⟨hk1, hkdvd, hfac, hkle⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hppos : 0 < p := hp.pos
  have hSne : S ≠ 0 := by omega
  have hpa_le : p ^ a ≤ S := by
    have h1 : p ^ a ≤ p ^ eP S p :=
      Nat.pow_le_pow_right hppos haep
    have h2 : p ^ eP S p ≤ S := by
      unfold eP
      exact Nat.pow_log_le_self p hSne
    exact h1.trans h2
  have hpa_mem : p ^ a ∈ Finset.Icc 1 S := by
    refine Finset.mem_Icc.mpr ⟨?_, hpa_le⟩
    exact Nat.one_le_pow a p hppos
  have hpa_dvd : p ^ a ∣ Nat.lcmUpto S := by
    rw [Nat.lcmUpto]
    simpa using (Finset.dvd_lcm (s := Finset.Icc 1 S) (f := id) hpa_mem)
  have hp_not_dvd : ¬ p ∣ k := by
    intro hpk
    have hlt := hfac p hp hpk
    omega
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hp_not_dvd
  have hcop_pa : Nat.Coprime (p ^ a) k := Nat.Coprime.pow_left a hcop
  have hprod_dvd : p ^ a * k ∣ Nat.lcmUpto S :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pa hpa_dvd hkdvd
  have hprod_ge : 1 ≤ p ^ a * k := by
    have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow a p hppos
    exact Nat.mul_le_mul hpa1 hk1
  exact ⟨hprod_dvd, hprod_ge⟩

/- ## Conditional chain -/

/-- `M1` (the direct uniform L1 bound) implies inverse-interval C-cover,
with the `p >= 11` domain handled by `subsetSumCover_of_l1` and the small
primes `p <= 10` handled by `small_prime_mOf_ge` and the trivial cover. -/
theorem inverseIntervalCover_of_M1 (h : M1) : InverseIntervalCover := by
  intro p hp_ne hp
  by_cases h11 : 11 ≤ p
  · have hL1 : ∑ h ∈ Hp p, ‖F p (mOf p) h‖ < (2 : ℝ) ^ (mOf p) := h p hp h11
    have hm : mOf p < p := mOf_lt_of_eleven hp h11
    exact subsetSumCover_of_l1 p (mOf p) hp hm hL1
  · have hp2 : 2 ≤ p := hp.two_le
    have hp10 : p ≤ 10 := by omega
    have hm : p - 1 ≤ mOf p := small_prime_mOf_ge p hp hp10
    exact subsetSumCover_trivial p (mOf p) hp hm

/-- Lane D alias: direct uniform L1 bound implies inverse-interval C-cover
(here `RDPhaseL1C35` is definitionally `M1`, with small primes handled by
`inverseIntervalCover_of_M1`). -/
theorem inverse_interval_cover_of_rdPhaseL1C35 (h : RDPhaseL1C35) :
    InverseIntervalCover :=
  inverseIntervalCover_of_M1 h

/-- Smooth denominator covering with parameter `eta` (the graph's
`smooth_denominator_covering_3eta`). -/
def SmoothDenominatorCovering3eta : Prop :=
  ∃ (C eta : ℝ) (S0 : ℕ),
    0 < C ∧ 0 < eta ∧ eta < 1 ∧
    ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta)) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))

/-- MISSING ANALYTIC/LITERATURE BRIDGE (named hypothesis, not proved here):
uniform digit decoupling, the local-cover-to-global-cover theorem (`LC_tgt`),
and the height/target inverse-interval cover `IRSC_tgt` turn the single-prime
inverse-interval C-cover into the smooth denominator covering identity at all
scales `S`. -/
def CcoverToSmoothHypothesis : Prop :=
  InverseIntervalCover → SmoothDenominatorCovering3eta

/-- `M2` implies the missing analytic/literature bridge
`CcoverToSmoothHypothesis`: given any inverse-interval C-cover, the costed
exact `m=1` assembly at height `N = C0*S*(log S)^(3-eta)` yields the smooth
denominator covering identity. -/
theorem ccoverToSmooth_of_M2 (hM2 : M2) : CcoverToSmoothHypothesis := by
  intro hInv
  rcases hM2 with ⟨C0, eta, hC0, h0, h1, S0, hcov⟩
  let S1 : ℕ := max S0 (Nat.ceil (Real.exp (max 1 (10 / C0))))
  refine ⟨C0, eta, max S1 6, hC0, h0, h1, ?_⟩
  intro S hS
  have hS0 : S0 ≤ S := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hS)
  have hSceil : Nat.ceil (Real.exp (max 1 (10 / C0))) ≤ S :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hS)
  have hS6 : 6 ≤ S := le_trans (le_max_right _ _) hS
  let N : ℕ := Nat.floor (C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta))
  have hloc : LocalResidueFeasible N S := by
    intro p hp_ne hp hpS a ha
    have haIcc := Finset.mem_Icc.mp ha
    have hle : mOf p ≤ budgetAt N p a :=
      budgetAt_ge_mOf hC0 h1 hp hpS hSceil haIcc.1 haIcc.2
    exact subsetSumCover_mono p (mOf p) (budgetAt N p a) hle (hInv p hp)
  rcases hcov S hS0 hloc with ⟨A, hAdm, hAheight, hAcost, hAid⟩
  have hAle : ∀ n ∈ A, 1 ≤ n := by
    intro n hn
    rcases hAdm n hn with ⟨p, a, k, hp, hpS, ha1, haep, hadm, rfl⟩
    exact (dvd_lcmUpto_of_admissible hp hpS haep hadm).2
  have hQpos : 0 < (Nat.lcmUpto S : ℝ) := by
    exact_mod_cast Nat.lcmUpto_pos S
  have hAdiv : ∀ n ∈ A, n ∣ Nat.lcmUpto S := by
    intro n hn
    rcases hAdm n hn with ⟨p, a, k, hp, hpS, ha1, haep, hadm, rfl⟩
    exact (dvd_lcmUpto_of_admissible hp hpS haep hadm).1
  have hApos : ∀ n ∈ A, 0 < (n : ℝ) := by
    intro n hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAle n hn
    linarith
  have hAharm : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) =
      1 - 1 / (Nat.lcmUpto S : ℝ) :=
    sum_inv_of_sum_Q_div hQpos hApos hAid
  exact ⟨A, hAle, hAdiv, hAheight, hAharm⟩

/-- Combined conditional chain up to the smooth denominator covering. -/
theorem smooth_covering_of_rdPhaseL1C35
    (hL1 : RDPhaseL1C35) (hBridge : CcoverToSmoothHypothesis) :
    SmoothDenominatorCovering3eta :=
  hBridge (inverseIntervalCover_of_M1 hL1)

/-- `M1 + M2` implies the smooth denominator covering `3-eta` conclusion. -/
theorem smooth_covering_of_M1_M2 (hM1 : M1) (hM2 : M2) :
    SmoothDenominatorCovering3eta :=
  smooth_covering_of_rdPhaseL1C35 hM1 (ccoverToSmooth_of_M2 hM2)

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
    have htwo : ((2 : ℝ) ^ S) = 2 ^ S := by norm_num
    -- `hlog : 2 * log (S+1) ≤ S * log 2`
    have hlog' : (2 : ℝ) * Real.log ((S : ℝ) + 1) ≤ (S : ℝ) * Real.log 2 := by
      -- `Real.log_pow` rewrote `log ((S+1)^2)` to `2 * log (S+1)` and `log (2^S)` to `S * log 2`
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
bounds `delta(N)` by `exp(-(log 2 / 2) S)` using Chebyshev's lower bound on `ψ`. -/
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

/-- Elementary reduction from a smooth denominator covering witness to the
Erdős 311 `delta` rate bound. -/
theorem delta_rate_of_smooth_covering
    (C eta : ℝ) (S0 : ℕ) (hC : 0 < C) (h0 : 0 < eta) (h1 : eta < 1)
    (hcov : ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta)) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 - eta)) := by
  let a : ℝ := 3 - eta
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_lt : a ≤ 3 := by dsimp [a]; linarith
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
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      positivity
    have hlimGT : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0lim hpos
    have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ 3 / x)⁻¹) atTop atTop :=
      hlimGT.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    field_simp [hxpos.ne', (pow_ne_zero 3 hlogpos.ne')]
  -- `x / (log x)^a → atTop` since `a = 3 - eta ≤ 3`.
  have hquotA : Tendsto (fun x : ℝ => x / (Real.log x) ^ a) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hquot3
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      simpa using h
    have hdenpos : 0 < (Real.log x) ^ a := Real.rpow_pos_of_pos (by linarith) a
    have hle_den : (Real.log x) ^ a ≤ (Real.log x) ^ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le hlog1 ha_lt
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
    filter_upwards [hge, eventually_ge_atTop 3] with N hge hN3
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
    have hpow_le : (Real.log (S : ℝ)) ^ (3 - eta) ≤ (Real.log (N : ℝ)) ^ a := by
      have h := Real.rpow_le_rpow hlogS_nonneg hlogS_le_logN ha_pos.le
      simpa [a] using h
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta) := hBle n hn
    have hstep2 : C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - eta) ≤
        C * (S : ℝ) * (Real.log (N : ℝ)) ^ a := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hpow_le hCS
    have hSle_x' : (S : ℝ) ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a := hSle_x
    have hstep3 : C * (S : ℝ) * (Real.log (N : ℝ)) ^ a ≤
        C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) * (Real.log (N : ℝ)) ^ a := by
      have hCS : C * (S : ℝ) ≤ C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) :=
        mul_le_mul_of_nonneg_left hSle_x' hC.le
      have hdennonneg : 0 ≤ (Real.log (N : ℝ)) ^ a := le_of_lt hdenNpos
      exact mul_le_mul_of_nonneg_right hCS hdennonneg
    have hstep4 : C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ a) * (Real.log (N : ℝ)) ^ a =
        C * c0 * (N : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hdenNpos.ne']
      ring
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
        (Real.log (N : ℝ)) ^ (3 - eta) := by
    have h1 : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ a ≤ (Real.log 2 / 2) * (S : ℝ) := by
      simpa [mul_div_assoc] using hS_lower
    have h2 : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (3 - eta) =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          (Real.log (N : ℝ)) ^ a) := by
      dsimp [a]
      ring
    rw [h2]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (3 - eta)) := Real.exp_le_exp.mpr hExp_le

/-- Full named-hypothesis conditional chain from the direct uniform L1 bound
to the target `delta(N)` rate. -/
theorem delta_rate_conditional
    (hL1 : RDPhaseL1C35) (hBridge : CcoverToSmoothHypothesis) :
    ∃ (C eta c : ℝ) (_S0 N0 : ℕ),
      0 < C ∧ 0 < eta ∧ eta < 1 ∧ 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 - eta)) := by
  rcases smooth_covering_of_rdPhaseL1C35 hL1 hBridge with
    ⟨C, eta, S0, hC, h0, h1, hcov⟩
  rcases delta_rate_of_smooth_covering C eta S0 hC h0 h1 hcov with
    ⟨c, N0, hc, hN⟩
  exact ⟨C, eta, c, S0, N0, hC, h0, h1, hc, hN⟩


/-- `M1 + M2` gives the full conditional `delta(N)` rate
`exp(-c N / (log N)^(3-eta))`. -/
theorem delta_rate_of_M1_M2 (hM1 : M1) (hM2 : M2) :
    ∃ (C eta c : ℝ) (_S0 N0 : ℕ),
      0 < C ∧ 0 < eta ∧ eta < 1 ∧ 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 - eta)) := by
  rcases smooth_covering_of_M1_M2 hM1 hM2 with
    ⟨C, eta, S0, hC, h0, h1, hcov⟩
  rcases delta_rate_of_smooth_covering C eta S0 hC h0 h1 hcov with
    ⟨c, N0, hc, hN⟩
  exact ⟨C, eta, c, S0, N0, hC, h0, h1, hc, hN⟩

/- ## Direct structured-pool route (Lane D, REPORT §9.2-9.4) -/

/-- Structured pool `D(Q)` of REPORT §9.2: powers of two `2^b` (`0 <= b <= A`)
and `q * 2^b` for odd primes `3 <= q <= 2Q-1`, where `A = log_2 Q`. -/
noncomputable def structuredPool (Q : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 Q + 1)).image (fun b => 2 ^ b) ∪
    (((Finset.Icc 3 (2 * Q - 1)).filter Nat.Prime).biUnion
      (fun q => (Finset.range (Nat.log 2 Q + 1)).image (fun b => q * 2 ^ b)))

/-- Exact smooth-divisor reciprocal identity at height `N`: a finite set `A`
of distinct divisors of `Q_S = lcm(1,...,S)`, all at most `N`, whose
reciprocals cover `1 - 1/Q_S` exactly (`sum Q_S/n = Q_S - 1`). -/
def exactSmoothSum (S N : ℕ) : Prop :=
  ∃ A : Finset ℕ,
    (∀ n ∈ A, 1 ≤ n) ∧
    (∀ n ∈ A, n ∣ Nat.lcmUpto S) ∧
    (∀ n ∈ A, n ≤ N) ∧
    (∑ n ∈ A, (Nat.lcmUpto S : ℚ) / (n : ℚ)) = (Nat.lcmUpto S : ℚ) - 1

/-- Lane D exact minimal height `N_req(S)` for the smooth-divisor identity.
The `sInf` is taken over the exact-sum heights together with the harmless
overflow sentinel `1001*S^3`. For every `S >= 1` the sentinel exceeds
`1000*S*(log S)^2`, so the `ExactSmoothHeightBound` inequality below forces
`Nreq S` to be an actual exact-sum height (not the sentinel). -/
noncomputable def Nreq (S : ℕ) : ℕ :=
  sInf ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3})

/-- Exact smooth-sum witnesses are monotone in the height bound. -/
lemma exactSmoothSum_mono {S N M : ℕ} (hNM : N ≤ M) (h : exactSmoothSum S N) :
    exactSmoothSum S M := by
  rcases h with ⟨A, hA1, hAdiv, hAle, hAsum⟩
  exact ⟨A, hA1, hAdiv, fun n hn => le_trans (hAle n hn) hNM, hAsum⟩

/-- Minimality of `Nreq S`: any exact smooth-sum height `N` is at least
`Nreq S` (the overflow sentinel only adds another element to the `sInf`). -/
lemma Nreq_le_of_exactSmoothSum {S N : ℕ} (h : exactSmoothSum S N) : Nreq S ≤ N := by
  have hmem : N ∈ ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3}) := Or.inl h
  exact Nat.sInf_le hmem

/-- Compound height-bound hypothesis (the earlier literal-`Nreq` packaging):
there exist `S_0 = exp(1000)` and `C_0 = 1000` such that
`N_req(S) <= C_0 S (log S)^2` for every `S >= S_0`. This packages existence
of the exact smooth-sum witness into the height inequality and is NOT the
canonical analytic `TailC0` below; keep the two hypotheses separate. -/
def ExactSmoothHeightBound : Prop :=
  ∃ S0 C0 : ℝ,
    S0 = Real.exp 1000 ∧ C0 = 1000 ∧
    ∀ S : ℕ, S0 ≤ (S : ℝ) →
      (Nreq S : ℝ) ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2

/-- Explicit threshold `S0 = exp(1000)` from Lemma `Tail(C0)`. -/
noncomputable def log2Threshold : ℕ := Nat.ceil (Real.exp 1000)

/-- The log-power-2 smooth denominator covering predicate matching Lemma
`Tail(C0)`: `N_req(S) <= C0 * S * (log S)^2`. -/
def SmoothDenominatorCoveringLog2 : Prop :=
  ∃ (C0 : ℝ) (S0 : ℕ),
    0 < C0 ∧
    ∀ S : ℕ, S0 ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 1 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ)) ∧
        (∑ n ∈ B, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))

/-- Named arithmetic hypothesis `TailC0` from REPORT section 9.3: the
central-binomial/lcm lower bound `theta(2Q) >= 1.3 Q` for powers of two
`Q >= 64`, and the prime reciprocal-square bound
`sum_{p <= S} (log p)^2 / p <= 0.694 (log S)^2` for `S >= exp 1000`.
The finite range `Q = 64,...,8192` is included in the universal lower bound;
the dyadic Chebyshev upper bound is Mathlib's `Chebyshev.theta_le_log4_mul_x`. -/
def TailC0 : Prop :=
  (∀ Q : ℕ, 64 ≤ Q → (∃ k : ℕ, Q = 2 ^ k) →
      (13 / 10 : ℝ) * (Q : ℝ) ≤ Chebyshev.theta (2 * (Q : ℝ))) ∧
  (∀ S : ℕ, Real.exp 1000 ≤ (S : ℝ) →
      (∑ p ∈ Nat.primesLE S,
          (Real.log (p : ℝ)) ^ (2 : ℕ) / (p : ℝ)) ≤
        (694 / 1000 : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ))

/-- Named hypothesis `StructuredPoolAssembly`: the capped structured-pool
digit assembly of REPORT section 9.2 turns the arithmetic hypothesis `TailC0`
into the exact identity `sum_{n in B} Q_S / n = Q_S - 1` with distinct divisors
`2 <= n | lcm(1,...,S)` and `n <= 1000 * S * (log S)^2`, for every
`S >= exp 1000`. -/
def StructuredPoolAssembly : Prop :=
  TailC0 →
    ∀ S : ℕ, log2Threshold ≤ S →
      ∃ B : Finset ℕ,
        (∀ n ∈ B, 2 ≤ n) ∧
        (∀ n ∈ B, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ B, (n : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ)) ∧
        (∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ)) = (Nat.lcmUpto S : ℝ) - 1)

/-- The elementary uniform interval lemma `UI(Q)` of REPORT §9.3: for every
power of two `Q >= 8`, with `M = 2Q-1`, `P = prod_{3 <= q <= M, q prime} q`,
`N0 = Q P`, and `T = #{odd primes <= M}`, the structured pool `D(Q)` covers
every residue modulo every prime `p > Q(2Q-1)` with `2N0 >= p`, with
reciprocal cost at most `(T-1)/Q + p/N0`. -/
def UniformInterval : Prop :=
  ∀ Q : ℕ, 8 ≤ Q → Q = 2 ^ (Nat.log 2 Q) →
    let T := ((Finset.Icc 3 (2 * Q - 1)).filter Nat.Prime).card
    let P := ∏ q ∈ (Finset.Icc 3 (2 * Q - 1)).filter Nat.Prime, q
    let N0 := Q * P
    (∀ (p : ℕ) [NeZero p], p.Prime → Q * (2 * Q - 1) < p → 2 * N0 ≥ p →
      ∀ r : ZMod p, ∃ Dr : Finset ℕ, Dr ⊆ structuredPool Q ∧
        (∑ d ∈ Dr, (d : ZMod p)⁻¹) = r ∧
        (∑ d ∈ Dr, (1 : ℝ) / (d : ℝ)) ≤
          ((T : ℝ) - 1) / (Q : ℝ) + (p : ℝ) / (N0 : ℝ))

/-- The arithmetic covering output of the direct construction:
`N_req(S) <= C * S * (log S)^2` for all sufficiently large `S`, with an
exact harmonic identity at height `C S (log S)^2`. -/
def DirectSmoothCoveringAtTwo : Prop :=
  ∃ (C : ℝ) (S0 : ℕ), 0 < C ∧
    ∀ S : ℕ, S0 ≤ S →
      ∃ A : Finset ℕ,
        (∀ n ∈ A, 1 ≤ n) ∧
        (∀ n ∈ A, n ∣ Nat.lcmUpto S) ∧
        (∀ n ∈ A, (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ 2) ∧
        (∑ n ∈ A, (1 : ℝ) / (n : ℝ) = 1 - 1 / (Nat.lcmUpto S : ℝ))

/-- `ExactSmoothHeightBound` yields the direct log-power-2 covering
`DirectSmoothCoveringAtTwo`: the overflow sentinel in `Nreq` is strictly
larger than `1000*S*(log S)^2` for `S >= 1`, so the height inequality
forces `Nreq S` to be a genuine exact smooth sum, which is then converted
from the rational identity `sum Q_S/n = Q_S - 1` to the real reciprocal
identity `sum 1/n = 1 - 1/Q_S`. This is the compound height hypothesis,
not the analytic `TailC0`. -/
theorem directSmoothCovering_of_ExactSmoothHeightBound
    (hTail : ExactSmoothHeightBound) :
    DirectSmoothCoveringAtTwo := by
  rcases hTail with ⟨S0, C0, hS0eq, hC0eq, hbound⟩
  obtain ⟨S0', hS0'⟩ := exists_nat_gt (Real.exp 1000)
  refine ⟨1000, S0', by norm_num, ?_⟩
  intro S hS
  have hS0le : S0 ≤ (S : ℝ) := by
    rw [hS0eq]
    have hcast : (S0' : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    linarith
  have hb : (Nreq S : ℝ) ≤ 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := by
    have h := hbound S hS0le
    simpa [hC0eq] using h
  have hSposNat : 0 < S := by
    have hS0pos : (0 : ℝ) < (S0' : ℝ) := by
      have := Real.exp_pos 1000
      linarith
    have hSreal : (0 : ℝ) < (S : ℝ) := by
      have hcast : (S0' : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      linarith
    exact_mod_cast hSreal
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hSposNat)
  have hlogS_nonneg : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg hS1
  have hposS : 0 < (S : ℝ) := by exact_mod_cast hSposNat
  have hlogS_le_S : Real.log (S : ℝ) ≤ (S : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hposS
    linarith
  have hlog_sq_le : (Real.log (S : ℝ)) ^ 2 ≤ (S : ℝ) ^ 2 :=
    pow_le_pow_left₀ hlogS_nonneg hlogS_le_S 2
  have hbound_le : 1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 ≤
      1000 * (S : ℝ) ^ 3 := by
    have hSnonneg : 0 ≤ (S : ℝ) := le_of_lt hposS
    calc
      1000 * (S : ℝ) * (Real.log (S : ℝ)) ^ 2
          ≤ 1000 * (S : ℝ) * (S : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
      _ = 1000 * (S : ℝ) ^ 3 := by ring
  have hsent_gt : 1000 * (S : ℝ) ^ 3 < ((1001 * S ^ 3 : ℕ) : ℝ) := by
    have hcast : ((1001 * S ^ 3 : ℕ) : ℝ) = 1001 * (S : ℝ) ^ 3 := by
      push_cast
      ring
    rw [hcast]
    have hS3pos : 0 < (S : ℝ) ^ 3 := by positivity
    nlinarith
  have hlt_sent : (Nreq S : ℝ) < ((1001 * S ^ 3 : ℕ) : ℝ) := by
    linarith
  have hnonempty : ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3}).Nonempty :=
    ⟨1001 * S ^ 3, by simp⟩
  have hmem : Nreq S ∈ ({N : ℕ | exactSmoothSum S N} ∪ {1001 * S ^ 3}) :=
    Nat.sInf_mem hnonempty
  have hneq_sent : Nreq S ≠ 1001 * S ^ 3 := by
    intro heq
    have hcastEq : (Nreq S : ℝ) = ((1001 * S ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast heq
    linarith
  have hex : exactSmoothSum S (Nreq S) := by
    rcases hmem with hm | hm
    · exact hm
    · exfalso
      apply hneq_sent
      simpa using hm
  rcases hex with ⟨A, hA1, hAdiv, hAleQ, hAsumQ⟩
  refine ⟨A, hA1, hAdiv, ?_, ?_⟩
  · intro n hn
    have hnQ : (n : ℝ) ≤ (Nreq S : ℝ) := by exact_mod_cast hAleQ n hn
    linarith [hAleQ n hn]
  · have hsumReal : (∑ n ∈ A, (Nat.lcmUpto S : ℝ) / (n : ℝ)) =
        (Nat.lcmUpto S : ℝ) - 1 := by
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) hAsumQ
      simpa using hcast
    have hQpos : 0 < (Nat.lcmUpto S : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos S
    have hterm : ∀ n ∈ A, ((Nat.lcmUpto S : ℝ) / (n : ℝ)) /
        (Nat.lcmUpto S : ℝ) = (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast hA1 n hn
      field_simp [hQpos.ne', hnpos.ne']
    calc
      (∑ n ∈ A, (1 : ℝ) / (n : ℝ))
          = ∑ n ∈ A, ((Nat.lcmUpto S : ℝ) / (n : ℝ)) /
              (Nat.lcmUpto S : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            exact (hterm n hn).symm
      _ = (∑ n ∈ A, (Nat.lcmUpto S : ℝ) / (n : ℝ)) /
            (Nat.lcmUpto S : ℝ) := by rw [Finset.sum_div]
      _ = ((Nat.lcmUpto S : ℝ) - 1) / (Nat.lcmUpto S : ℝ) := by rw [hsumReal]
      _ = 1 - 1 / (Nat.lcmUpto S : ℝ) := by
            field_simp [hQpos.ne']

/-- The two log-power-2 smooth-covering predicates (`DirectSmoothCoveringAtTwo`
and Lane D's `SmoothDenominatorCoveringLog2`) are definitionally the same
condition apart from binder names and `^2` notation; keep both canonical names
while recording their equivalence. -/
theorem smoothDenominatorCoveringLog2_iff_direct :
    SmoothDenominatorCoveringLog2 ↔ DirectSmoothCoveringAtTwo := by
  constructor
  · rintro ⟨C, S0, hC, hcov⟩
    refine ⟨C, S0, hC, ?_⟩
    intro S hS
    obtain ⟨B, h1, hdiv, hle, hsum⟩ := hcov S hS
    exact ⟨B, h1, hdiv, hle, hsum⟩
  · rintro ⟨C, S0, hC, hcov⟩
    refine ⟨C, S0, hC, ?_⟩
    intro S hS
    obtain ⟨B, h1, hdiv, hle, hsum⟩ := hcov S hS
    exact ⟨B, h1, hdiv, hle, hsum⟩

/-- The compound `ExactSmoothHeightBound` yields Lane D's log-power-2 covering
predicate (via `DirectSmoothCoveringAtTwo`); this does NOT identify it with the
canonical analytic `TailC0`. -/
theorem smoothDenominatorCoveringLog2_of_ExactSmoothHeightBound
    (h : ExactSmoothHeightBound) : SmoothDenominatorCoveringLog2 :=
  smoothDenominatorCoveringLog2_iff_direct.mpr
    (directSmoothCovering_of_ExactSmoothHeightBound h)

/-- Earlier UI-based assembly hypothesis (kept for the phase-mix/UI route):
the compound `ExactSmoothHeightBound` and the uniform interval lemma `UI`
imply the direct log-power-2 covering `DirectSmoothCoveringAtTwo`. -/
def StructuredPoolAssemblyFromUI : Prop :=
  ExactSmoothHeightBound → UniformInterval → DirectSmoothCoveringAtTwo

/-- Alias matching the Lane D report name `StructuredAssembly` for the
canonical analytic `StructuredPoolAssembly`. -/
def StructuredAssembly : Prop := StructuredPoolAssembly

/-- The structured assembly implies the log-power-2 smooth denominator
covering predicate. -/
theorem smooth_covering_log2_of_tailC0
    (hTail : TailC0) (hAsm : StructuredPoolAssembly) :
    SmoothDenominatorCoveringLog2 := by
  refine ⟨1000, log2Threshold, by norm_num, ?_⟩
  intro S hS
  obtain ⟨B, hB2, hBdiv, hBle, hBsum⟩ := hAsm hTail S hS
  refine ⟨B, ?_, hBdiv, hBle, ?_⟩
  · intro n hn
    have := hB2 n hn
    omega
  · have hQpos : 0 < (Nat.lcmUpto S : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos S
    have hdiv : ∀ n ∈ B, (1 : ℝ) / (n : ℝ) =
        ((Nat.lcmUpto S : ℝ) / (n : ℝ)) / (Nat.lcmUpto S : ℝ) := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have h2 := hB2 n hn
        exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0, hQpos.ne']
    calc
      ∑ n ∈ B, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ B, ((Nat.lcmUpto S : ℝ) / (n : ℝ)) / (Nat.lcmUpto S : ℝ) :=
            Finset.sum_congr rfl hdiv
      _ = (∑ n ∈ B, (Nat.lcmUpto S : ℝ) / (n : ℝ)) / (Nat.lcmUpto S : ℝ) := by
            rw [Finset.sum_div]
      _ = ((Nat.lcmUpto S : ℝ) - 1) / (Nat.lcmUpto S : ℝ) := by rw [hBsum]
      _ = 1 - 1 / (Nat.lcmUpto S : ℝ) := by
            field_simp [hQpos.ne']

/-- Any log-power-2 smooth covering implies the `3 - eta` covering predicate
with `eta = 1/2` (using `log S >= 1`). -/
theorem smooth_covering_3eta_of_log2 (h : SmoothDenominatorCoveringLog2) :
    SmoothDenominatorCovering3eta := by
  rcases h with ⟨C0, S0, hC0, hcov⟩
  refine ⟨C0, (1 / 2 : ℝ), max S0 (Nat.ceil (Real.exp 1)), hC0,
    by norm_num, by norm_num, ?_⟩
  intro S hS
  have hS0 : S0 ≤ S := le_trans (le_max_left _ _) hS
  have hthr : Nat.ceil (Real.exp 1) ≤ S := le_trans (le_max_right _ _) hS
  obtain ⟨B, h1, hdiv, hle, hsum⟩ := hcov S hS0
  refine ⟨B, h1, hdiv, ?_, hsum⟩
  intro n hn
  have hExp : Real.exp 1 ≤ (S : ℝ) := by
    exact le_trans (Nat.le_ceil (Real.exp 1)) (by exact_mod_cast hthr)
  have hlog1 : 1 ≤ Real.log (S : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hExp
    simpa using h
  have hpow : (Real.log (S : ℝ)) ^ (2 : ℕ) ≤
      (Real.log (S : ℝ)) ^ (3 - (1 / 2 : ℝ)) := by
    have h2 : ((2 : ℕ) : ℝ) ≤ 3 - (1 / 2 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow_of_exponent_le hlog1 h2
    simpa [Real.rpow_natCast] using hr
  calc
    (n : ℝ) ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ) := hle n hn
    _ ≤ C0 * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - (1 / 2 : ℝ)) := by
      have hCS : 0 ≤ C0 * (S : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hpow hCS

/-- The log-power-2 direct covering implies the graph's
`smooth_denominator_covering_3eta` conclusion (choosing `eta = 1/2`, since
`2 <= 3 - 1/2 = 5/2` and `log S >= 1` for `S >= 6`). -/
theorem smoothCovering3eta_of_direct (hD : DirectSmoothCoveringAtTwo) :
    SmoothDenominatorCovering3eta := by
  rcases hD with ⟨C, S0, hC, hcov⟩
  refine ⟨C, 1 / 2, max S0 6, hC, by norm_num, by norm_num, ?_⟩
  intro S hS
  have hS0 : S0 ≤ S := le_trans (le_max_left _ _) hS
  have hS6 : 6 ≤ S := le_trans (le_max_right _ _) hS
  rcases hcov S hS0 with ⟨A, hA1, hAdiv, hAle, hAsum⟩
  refine ⟨A, hA1, hAdiv, ?_, hAsum⟩
  intro n hn
  have hlogS : 1 ≤ Real.log (S : ℝ) := by
    have h6 : (6 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS6
    have hExp : Real.exp 1 ≤ (S : ℝ) := by
      exact le_trans (le_of_lt Real.exp_one_lt_three) (by linarith)
    have h := Real.log_le_log (Real.exp_pos 1) hExp
    simpa using h
  have hpow_le : (Real.log (S : ℝ)) ^ 2 ≤
      (Real.log (S : ℝ)) ^ (3 - (1 / 2 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hlogS
      (by norm_num : (2 : ℝ) ≤ 3 - (1 / 2 : ℝ))
    simpa [Real.rpow_natCast] using h
  have hCS : 0 ≤ C * (S : ℝ) := by positivity
  calc
    (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := hAle n hn
    _ ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ (3 - (1 / 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hpow_le hCS

/-- Direct route up to the graph's smooth denominator covering. -/
theorem smooth_covering3eta_of_TailC0_assembly
    (hTail : TailC0) (_hUI : UniformInterval) (hAss : StructuredPoolAssembly) :
    SmoothDenominatorCovering3eta :=
  smooth_covering_3eta_of_log2 (smooth_covering_log2_of_tailC0 hTail hAss)

/-- Direct route implies the named bridge `CcoverToSmoothHypothesis`. -/
theorem ccoverToSmooth_of_direct
    (hTail : TailC0) (hUI : UniformInterval) (hAss : StructuredPoolAssembly) :
    CcoverToSmoothHypothesis :=
  fun _ => smooth_covering3eta_of_TailC0_assembly hTail hUI hAss

/-- Conditional `delta(N)` rate along the direct log-power-2 route. -/
theorem delta_rate_direct_conditional
    (hTail : TailC0) (hUI : UniformInterval) (hAss : StructuredPoolAssembly) :
    ∃ (C eta c : ℝ) (_S0 N0 : ℕ),
      0 < C ∧ 0 < eta ∧ eta < 1 ∧ 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 - eta)) := by
  rcases smooth_covering3eta_of_TailC0_assembly hTail hUI hAss with
    ⟨C, eta, S0, hC, h0, h1, hcov⟩
  rcases delta_rate_of_smooth_covering C eta S0 hC h0 h1 hcov with
    ⟨c, N0, hc, hN⟩
  exact ⟨C, eta, c, S0, N0, hC, h0, h1, hc, hN⟩

/-- The smooth-covering-to-delta rate reduction with height exponent `2`:
`DirectSmoothCoveringAtTwo` implies the exact log-power-2 rate
`Erdos311.delta N <= exp(-c N / (log N)^2)`. -/
theorem delta_rate_of_direct_two (hD : DirectSmoothCoveringAtTwo) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  rcases hD with ⟨C, S0, hC, hcov⟩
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
  have hquot2 : Tendsto (fun x : ℝ => x / (Real.log x) ^ 2) atTop atTop := by
    have h0lim : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero)
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 2 / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      positivity
    have hlimGT : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0lim hpos
    have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ 2 / x)⁻¹) atTop atTop :=
      hlimGT.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    field_simp [hxpos.ne', (pow_ne_zero 2 hlogpos.ne')]
  have hlimNat : Tendsto (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 2) atTop atTop :=
    hquot2.comp tendsto_natCast_atTop_atTop
  let M : ℝ := max ((S0 : ℝ) + 1) 7
  have hMpos : 0 < M := by
    dsimp [M]
    have : (0 : ℝ) ≤ (S0 : ℝ) := Nat.cast_nonneg S0
    positivity
  have hge : ∀ᶠ N : ℕ in atTop, M / c0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    hlimNat.eventually_ge_atTop (M / c0)
  have hEvent : ∀ᶠ N : ℕ in atTop,
      M ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ∧ 3 ≤ N := by
    filter_upwards [hge, eventually_ge_atTop 3] with N hge hN3
    refine ⟨?_, hN3⟩
    have hmul : c0 * (M / c0) ≤ c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hge hc0_pos.le
    have hleft : c0 * (M / c0) = M := by field_simp [hc0_pos.ne']
    have hright : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by rw [mul_div_assoc]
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
  have hdenNpos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
  have hdenN1 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlogN1 2
    simpa using h
  let x : ℝ := c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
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
    have h2 : 1 * (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      nlinarith [hdenN1, hNnonneg]
    linarith
  have hSle_N : S ≤ N := by
    have hcast : (S : ℝ) ≤ (N : ℝ) := le_trans hSle_x hx_le_N
    exact_mod_cast hcast
  rcases hcov S hSge_S0 with ⟨A, hA1, hAdiv, hAle, hAsum⟩
  have hAsub : A ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc]
    refine ⟨hA1 n hn, ?_⟩
    have hlogS_le_logN : Real.log (S : ℝ) ≤ Real.log (N : ℝ) := by
      have hSpos' : 0 < (S : ℝ) := by exact_mod_cast hSpos
      have hSN' : (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSle_N
      exact Real.log_le_log hSpos' hSN'
    have hlogS_nonneg : 0 ≤ Real.log (S : ℝ) := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
      exact Real.log_nonneg hS1
    have hpow_le : (Real.log (S : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogS_nonneg hlogS_le_logN 2
    have hstep1 : (n : ℝ) ≤ C * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 := hAle n hn
    have hstep2 : C * (S : ℝ) * (Real.log (S : ℝ)) ^ 2 ≤
        C * (S : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hpow_le hCS
    have hSle_x' : (S : ℝ) ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hSle_x
    have hstep3 : C * (S : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 := by
      have hCS : C * (S : ℝ) ≤ C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hSle_x' hC.le
      have hdennonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 := le_of_lt hdenNpos
      exact mul_le_mul_of_nonneg_right hCS hdennonneg
    have hstep4 : C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 2 =
        C * c0 * (N : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hdenNpos.ne']
      ring
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      have hNnonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
      nlinarith [hCc0, hNnonneg]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hAsub hAsum
  have hS_lower : (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
      (Real.log (N : ℝ)) ^ 2 ≤ (Real.log 2 / 2) * (S : ℝ) := by
    have hmul : (Real.log 2 / 2) * (x / 2) ≤ (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hleft : (Real.log 2 / 2) * (x / 2) =
        (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
          (Real.log (N : ℝ)) ^ 2 := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    linarith
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
    have h1 : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 ≤ (Real.log 2 / 2) * (S : ℝ) := by
      simpa [mul_div_assoc] using hS_lower
    have hneg : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 =
        -((((Real.log 2 / 2) * c0 / 2) * (N : ℝ)) /
          (Real.log (N : ℝ)) ^ 2) := by ring
    rw [hneg]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2) := Real.exp_le_exp.mpr hExp_le

/-- Direct log-power-2 rate bound for `delta(N)` from the smooth covering
predicate (same elementary Chebyshev/floor argument as
`delta_rate_of_smooth_covering`, with exponent `2`). -/
theorem delta_rate_log2_of_smooth_covering (h : SmoothDenominatorCoveringLog2) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤
          Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) := by
  rcases h with ⟨C, S0, hC, hcov⟩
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
  have hquot2 : Tendsto (fun x : ℝ => x / (Real.log x) ^ (2 : ℕ)) atTop atTop := by
    have h0lim : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℕ) / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero)
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ (2 : ℕ) / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      positivity
    have hlimGT : Tendsto (fun x : ℝ => (Real.log x) ^ (2 : ℕ) / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0lim hpos
    have hinv : Tendsto (fun x : ℝ => ((Real.log x) ^ (2 : ℕ) / x)⁻¹) atTop atTop :=
      hlimGT.inv_tendsto_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    field_simp [hxpos.ne', (pow_ne_zero 2 hlogpos.ne')]
  have hlimNat : Tendsto (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) atTop atTop :=
    hquot2.comp tendsto_natCast_atTop_atTop
  let M : ℝ := max ((S0 : ℝ) + 1) 7
  have hMpos : 0 < M := by
    dsimp [M]
    have : (0 : ℝ) ≤ (S0 : ℝ) := Nat.cast_nonneg S0
    positivity
  have hge : ∀ᶠ N : ℕ in atTop,
      M / c0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ) :=
    hlimNat.eventually_ge_atTop (M / c0)
  have hEvent : ∀ᶠ N : ℕ in atTop,
      M ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ) ∧ 3 ≤ N := by
    filter_upwards [hge, eventually_ge_atTop 3] with N hge hN3
    refine ⟨?_, hN3⟩
    have hmul : c0 * (M / c0) ≤
        c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hge hc0_pos.le
    have hleft : c0 * (M / c0) = M := by field_simp [hc0_pos.ne']
    have hright : c0 * ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) =
        c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ) := by rw [mul_div_assoc]
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hEvent
  refine ⟨(Real.log 2 / 2) * c0 / 2, N0, ?_, ?_⟩
  · exact div_pos (mul_pos hlog2pos hc0_pos) (by norm_num)
  intro N hN
  obtain ⟨hMle, hN3⟩ := hN0 N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hExpN : Real.exp 1 ≤ (N : ℝ) :=
      le_of_lt (lt_of_lt_of_le Real.exp_one_lt_three h3N)
    have h := Real.log_le_log (Real.exp_pos 1) hExpN
    simpa using h
  have hlogNpos : 0 < Real.log (N : ℝ) := by linarith
  have hdenNpos : 0 < (Real.log (N : ℝ)) ^ (2 : ℕ) := pow_pos hlogNpos 2
  have hdenN1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by
    calc (1 : ℝ) = 1 ^ (2 : ℕ) := by norm_num
      _ ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := by gcongr
  let x : ℝ := c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)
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
    have h2 : 1 * (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℕ) := by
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
    have hpow_le : (Real.log (S : ℝ)) ^ (2 : ℕ) ≤
        (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      exact pow_le_pow_left₀ hlogS_nonneg hlogS_le_logN 2
    have hstep1 : (n : ℝ) ≤
        C * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ) := hBle n hn
    have hstep2 : C * (S : ℝ) * (Real.log (S : ℝ)) ^ (2 : ℕ) ≤
        C * (S : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      have hCS : 0 ≤ C * (S : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hpow_le hCS
    have hSle_x' : (S : ℝ) ≤ c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ) := hSle_x
    have hstep3 : C * (S : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℕ) ≤
        C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) *
          (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      have hCS : C * (S : ℝ) ≤
          C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hSle_x' hC.le
      have hdennonneg : 0 ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) := le_of_lt hdenNpos
      exact mul_le_mul_of_nonneg_right hCS hdennonneg
    have hstep4 : C * (c0 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) *
          (Real.log (N : ℝ)) ^ (2 : ℕ) = C * c0 * (N : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hdenNpos.ne']
      ring
    have hstep5 : C * c0 * (N : ℝ) ≤ (N : ℝ) := by
      have hNnonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
      nlinarith [hCc0, hNnonneg]
    have hleReal : (n : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hleReal
  have hdeltaS : Erdos311.delta N ≤
      Real.exp (-(Real.log 2 / 2) * (S : ℝ)) :=
    delta_le_of_smooth_cover hSge6 hBsub hBsum
  have hS_lower : (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
      (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log 2 / 2) * (S : ℝ) := by
    have hmul : (Real.log 2 / 2) * (x / 2) ≤ (Real.log 2 / 2) * (S : ℝ) :=
      mul_le_mul_of_nonneg_left hSge_half hlog2pos.le
    have hleft : (Real.log 2 / 2) * (x / 2) =
        (Real.log 2 / 2) * c0 / 2 * (N : ℝ) /
          (Real.log (N : ℝ)) ^ (2 : ℕ) := by
      dsimp [x]
      field_simp [hdenNpos.ne']
    linarith
  have hExp_le : -(Real.log 2 / 2) * (S : ℝ) ≤
      -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (2 : ℕ) := by
    have h1 : ((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log 2 / 2) * (S : ℝ) := by
      simpa [mul_div_assoc] using hS_lower
    have h2 : -((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (2 : ℕ) =
        -(((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
          (Real.log (N : ℝ)) ^ (2 : ℕ)) := by ring
    rw [h2]
    linarith
  calc
    Erdos311.delta N ≤ Real.exp (-(Real.log 2 / 2) * (S : ℝ)) := hdeltaS
    _ ≤ Real.exp (-((Real.log 2 / 2) * c0 / 2) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (2 : ℕ)) := Real.exp_le_exp.mpr hExp_le

/-- Clean implication from the two named hypotheses to the log-power-2
`delta(N)` rate bound. -/
theorem delta_rate_log2_conditional
    (hTail : TailC0) (hAsm : StructuredPoolAssembly) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤
          Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) :=
  delta_rate_log2_of_smooth_covering (smooth_covering_log2_of_tailC0 hTail hAsm)

/-- Direct-route graph-rate theorem: `TailC0`, `UniformInterval`, and
`StructuredPoolAssembly` imply the exact log-power-2 bound
`Erdos311.delta N <= exp(-c N / (log N)^2)`. -/
theorem delta_rate_direct_log2_conditional
    (hTail : TailC0) (_hUI : UniformInterval) (hAss : StructuredPoolAssembly) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
  delta_rate_log2_conditional hTail hAss

/-- Height-hypothesis-only graph-rate theorem: `ExactSmoothHeightBound`
already implies `DirectSmoothCoveringAtTwo` via the `Nreq` sentinel, and
hence the log-power-2 rate bound. This uses the compound height hypothesis,
not the canonical analytic `TailC0`. -/
theorem delta_rate_direct_log2_of_ExactSmoothHeightBound
    (hTail : ExactSmoothHeightBound) :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
  delta_rate_of_direct_two
    (directSmoothCovering_of_ExactSmoothHeightBound hTail)

end Erdos311PhaseMix


/-! ## End-to-end audit: unconditional main theorem -/

namespace Erdos311AuditAdapter

theorem exactSmoothHeightBound_finalAssembly_to_phaseMix
    (h : Erdos311FinalAssembly.ExactSmoothHeightBound) :
    Erdos311PhaseMix.ExactSmoothHeightBound := h

end Erdos311AuditAdapter

theorem exactSmoothHeightBound_phaseMix_unconditional :
    Erdos311PhaseMix.ExactSmoothHeightBound :=
  Erdos311AuditAdapter.exactSmoothHeightBound_finalAssembly_to_phaseMix
    (exactSmoothHeightBound_of_hStruct Erdos311Bridge.hStruct_from_UniformInterval)

theorem delta_rate_log2_unconditional :
    ∃ (c : ℝ) (N0 : ℕ), 0 < c ∧
      ∀ N : ℕ, N0 ≤ N →
        Erdos311.delta N ≤ Real.exp (-c * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
  Erdos311PhaseMix.delta_rate_direct_log2_of_ExactSmoothHeightBound
    exactSmoothHeightBound_phaseMix_unconditional
