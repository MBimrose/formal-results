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
# Unit fraction sums near 1: an upper bound with iterated logarithms (Erdős Problem 311)

`Erdos311.delta N` is the least non-zero distance from 1 to a sum of distinct unit fractions with
denominators at most `N`. For every fixed depth `k ≥ 1` the main theorem gives `c > 0` and `N₀` with
`delta N ≤ exp (-c * N / (log N * log log N * ... * log^(k) N * (log^(k+1) N) ^ 2))` for all `N ≥ N₀`.
The case `k = 1` is stated separately: `delta N ≤ exp (-c * N / (log N * (log log N) ^ 2))`.

These are upper bounds only. They do not decide whether `-log (delta N) / N` has a limit.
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

/-- For every depth `k ≥ 1` there are `c > 0` and `N₀` such that for every `N ≥ N₀`
`δ(N) ≤ exp(-c N / (log N · log log N ⋯ log^(k) N · (log^(k+1) N)²))`,
where `log^(j)` is the `j`-fold iterated logarithm. -/
theorem delta_le_exp_neg_div_iteratedLog :
    ∀ k : ℕ, 1 ≤ k → ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        delta N ≤ Real.exp (-c * (N : ℝ) /
          ((∏ j ∈ Finset.range k, iteratedLog (j + 1) (N : ℝ)) * (iteratedLog (k + 1) (N : ℝ)) ^ 2)) := by
  sorry

/-- The case `k = 1`: there are `c > 0` and `N₀` such that
`δ(N) ≤ exp(-c N / (log N · (log log N)²))` for every `N ≥ N₀`. -/
theorem delta_le_exp_neg_div_log_mul_log_log_sq :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        delta N ≤ Real.exp (-c * (N : ℝ) /
          (Real.log (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2)) := by
  sorry

end Erdos311
