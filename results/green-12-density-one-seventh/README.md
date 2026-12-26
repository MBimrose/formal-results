# Green's Problem 12 for sets of density at least 1/7

> **Status: registered as PALOMAR-2026-12-25-000132 in the Palomar registry.** Kernel-checked in Lean 4 with Mathlib. No human has read the
> mathematics of the proof line by line (see "Review status").
>
> **Correction, 26 December 2026.** This threshold is not new. G. H. Liu's repository
> [GaryHaoyuLiu/green-12](https://github.com/GaryHaoyuLiu/green-12) contains a Lean proof of the same
> statement (`G12.green12_one_seventh`) in its first commit, dated 16 December 2026, eight days before
> ours, and reaches density 2/19 in a commit of the same day. An earlier version of this page said that
> 1/4 was the lowest earlier threshold we found and that 1/7 was first presented here. That was wrong:
> our search missed Liu's repository. The Lean proof here is correct as checked and is a separate
> proof; we claim no priority. See LITERATURE.md.

## Result

Let G be a finite abelian group of order N and let A ⊆ G have density α = |A|/N.
[Problem 12 of Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.12)
asks whether there are always at least α¹⁵N¹⁰ tuples (x₀, …, x₄, y₀, …, y₄) ∈ G¹⁰ with
xᵢ + yⱼ ∈ A whenever j ∈ {i, i+1, i+2} (indices modulo 5). This is Sidorenko's inequality for the
ten-vertex Möbius ladder K₅,₅ minus a Hamilton cycle, with a host graph given by sums in an abelian group.

**Theorem.** If N ≤ 7|A|, that is α ≥ 1/7, then the number of such tuples is at least α¹⁵N¹⁰.

The Lean statement (`Green12.green_12_of_density_ge_one_seventh`) is the statement `Green12.green_12`
of the Formal Conjectures project with the one added hypothesis `Fintype.card G ≤ 7 * A.card`.

The proof gives a little more (`Green12Density5.t5_ge_one_seven` in `Solution.lean`, not a compared
theorem): for every f : G → [0, 7] with mean 1, the normalized weighted count
t(f) = E ∏ᵢ f(uᵢ+vᵢ₋₁) f(uᵢ+vᵢ) f(uᵢ+vᵢ₊₁) is at least 1.

This is a partial result and not the best one known: Liu's Lean theorems cover α ≥ 2/19, and a
preprint of A. R. Pullagurla (26 December 2026) claims α ≥ 4/39. The problem stays open below that.

## Figure

![Density ranges in which the inequality of Green's Problem 12 is proved](figure/green12_density.png)

Ranges of the density α in which the inequality is proved for every finite abelian group and every
set: Peng and Wu (α ≥ 5/13), the quarter-density theorem of the solved-conjectures project
(α ≥ 1/4), Liu (α ≥ 1/7 and then α ≥ 2/19, Lean, 16 December 2026), this work (α ≥ 1/7, 24 December
2026) and the preprint of Pullagurla (α ≥ 4/39, 26 December 2026, not checked by us). The earlier results hold for more general hosts and for all odd
ladder lengths; only their consequence for Green's question is drawn. The figure illustrates the
statement; it is not part of the proof.

## Why this is of interest

The ten-vertex Möbius ladder is the smallest graph for which Sidorenko's conjecture is not decided,
and Green's question is its case of abelian sum hosts. The earlier density thresholds are
10/17, 9/20, 5/13, 1/4 and, in Lean, Liu's 1/7 down to 2/19 (LITERATURE.md). What this package adds
is a second, separately written Lean proof of the 1/7 case against the Formal Conjectures statement. Arguments by density alone get harder as α falls, because the weight
function 1_A/α is bounded by 1/α only. The proof here combines a spectral argument for sets of small
additive energy with an operator inequality for sets of large additive energy, and the two ranges
overlap for α ≥ 1/7.

## Idea of the proof

Write f = 1_A/α, so 0 ≤ f ≤ M = 1/α and f has mean 1. Let x + 1 be the normalized additive energy
of f (the sum of the fourth powers of the absolute values of its Fourier coefficients).
The count is Tr T⁵ for the self-adjoint "rung operator" T with kernel f(u+v′) f(u′+v) on
L²(f(u+v)). Its largest eigenvalue is at least 1 + x.

1. **Small energy (x ≤ 0.105).** Tr T⁵ ≥ (1+x)⁵ minus the sum of the fifth powers of the negative
   eigenvalues. The negative part of T is dominated by an explicit positive operator that splits
   into blocks indexed by characters. In each block one pair of characters is treated exactly and
   the others through a Gram matrix L with 0 ≤ L ≤ M. Jensen's inequality in an eigenbasis and a
   bound of the off-diagonal Gram entries by Fourier coefficients give an upper bound for the negative part that is below
   (1+x)⁵ − 1 in this range.
2. **Large energy (x ≥ 0.105).** With h = T1 and D the multiplication by h, the operator T + D/3 is
   positive semidefinite. Expanding Tr T⁵ around this and using Cauchy–Schwarz gives
   Tr T⁵ ≥ (9y⁶ + 100y⁵ − M²y⁴)/108 with y = 1 + x, which exceeds 1 for M = 7 and y ≥ 1.105. This
   part needs no characters and holds for every kernel with values in [0, M] and row and column
   means 1.

## Credit

- The rung operator for Möbius ladders is due to **H. Peng and Y. Wu** (see LITERATURE.md).
- The positivity of T + D/3 and the idea of a separate bound for large energy come from the
  **quarter-density proof (QUARTER.md) of the solved-conjectures project** of Cinna Davis
  (12 December 2026). The derivation of step 2 here is our own, and it
  holds down to lower densities.
- The statement is the one of the **Formal Conjectures** project.
- Everything else was produced by Claude agents (Anthropic) operated by the author, starting from
  partial results of the author's in-house proving system (see `formalization.yaml`).

## Files

| File | Content |
|---|---|
| `Challenge.lean` | the statement, with `sorry` |
| `Solution.lean` | the proof (5,346 lines) |
| `comparator.json` | the compared theorem and the permitted axioms |
| `LITERATURE.md` | what we searched and what we found |
| `CHECKS.md` | the checks that were run |

## Review status

No human has checked the mathematics. The Lean proof is checked by the Lean kernel and by
Comparator. The account above was written from the Lean source and the working notes of the proof.
