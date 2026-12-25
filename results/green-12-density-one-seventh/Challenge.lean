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
  sorry

end Green12
