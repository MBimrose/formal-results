# Unit fraction sums near 1: an upper bound with iterated logarithms (Erdős Problem 311)

> **Status: registered as PALOMAR-2026-12-24-000282 in the Palomar registry.** Kernel-checked in Lean 4 with Mathlib. No human has read the
> mathematics of the proof line by line (see "Review status").

## Result

For N ≥ 1 let δ(N) be the least non-zero value of |1 − Σ_{n∈A} 1/n| over all A ⊆ {1, …, N}.
Write log^(j) for the j-fold iterated natural logarithm.

**Theorem.** For every integer k ≥ 1 there are c > 0 and N₀ such that for every N ≥ N₀

  δ(N) ≤ exp(−cN / (log N · log log N ⋯ log^(k) N · (log^(k+1) N)²)).

**Case k = 1.** There are c > 0 and N₀ such that δ(N) ≤ exp(−cN/(log N · (log log N)²)) for every N ≥ N₀.

The constants depend on k. These are upper bounds only. They do not settle Erdős Problem 311, which
asks whether δ(N) = exp(−(c+o(1))N) for some c ∈ (0, 1). They show that −log δ(N)/N is at least
c/(log N · (log log N)²) and so cannot tend to 0 much faster than 1/log N.

An unrefereed Lean development by BarkaszPeter ("Astra", 18 December 2026), which assumes a
logarithmic determinant inequality formalized elsewhere, claims that −log δ(N)/N has no finite
positive limit. It gives no upper bound for δ(N) and leaves open whether the ratio tends to 0. The
theorem here is compatible with it. A heuristic on the problem's discussion page suggests
δ(N) ≥ exp(−O(N log log N / log N)); if that is right, the case k = 1 is sharp up to the factor
(log log N)³ in the exponent (see LITERATURE.md).

## Figure

![Exact small values of δ(N), and the size of the known upper bounds](figure/erdos311_bounds.png)

**(a)** Exact values of −log δ(N) for N ≤ 36 (black), computed by `figure/compute.py`, and
log lcm(1, …, N) (gray), which −log δ(N) cannot exceed.
**(b)** Shape of the lower bounds for −log δ(N)/N that follow from upper bounds on δ(N): this work
for k = 1 (vermillion), our first-level bound 1/(log N)² (blue, Step 2 below) and Tang's bound of
January 2026 (black). All constants are unspecified and are set to 1 here, so only the shapes can be
compared. The dotted line 1/log N is for scale and is not a theorem. The figure illustrates the
statement; it is not part of the proof.

## Why this is of interest

The trivial lower bound is δ(N) ≥ 1/lcm(1, …, N) = exp(−(1+o(1))N). The best upper bound we found
is that of Q. Tang (note, 15 January 2026), quoted on the Erdős Problems site:

  δ(N) ≤ exp(−c₀ N / ((log N)³ (log log N)³)).

The theorem here lowers the power of log N in the denominator from 3 to 1, which is the natural
limit of the method: the reduction in Step 1 cannot give more than N/log N in the exponent without
a new idea, and the heuristic above suggests that the truth is near that size. Tang's proof refines
a Fourier-analytic lemma of Liu and Sawhney. The proof here is elementary and does not use their
lemma: it proves a first bound with (log N)² by an explicit construction and then applies that
construction to itself.

## The proof

Write L_S = lcm(1, …, S).

**Step 1: reduction.** Suppose distinct integers n ≤ N have reciprocals adding up to exactly
1 − 1/L_S. Then δ(N) ≤ 1/L_S ≤ exp(−(log 2 / 2) S). So we want S as large as possible in terms of N.

**Step 2: covering theorem (first level).** For every S ≥ e¹⁰⁰⁰ there is a finite set B of divisors of L_S, each at
most 1000 S (log S)², with Σ_{n∈B} 1/n = 1 − 1/L_S exactly. Taking S to be a small constant times
N/(log N)² gives δ(N) ≤ exp(−cN/(log N)²). Steps 3 to 5 prove this covering theorem; Steps 6 and 7
improve it.

**Step 3: one prime at a time.** B is built by going through the primes p ≤ S from the largest to
the smallest and, for each p, through the powers pᵃ ≤ S. The new terms are 1/(pᵃk), where k has only
prime factors below p. The integers k are chosen so that T = Σ_{n∈B} L_S/n becomes −1 modulo the
full power of p in L_S. Terms added later, for smaller primes, do not change this. At the end
L_S divides T + 1.

**Step 4: every residue is available cheaply.** To steer T modulo p we need, for each residue r
modulo p, a set of small distinct k with Σ 1/k ≡ r (mod p). For p ≥ 1000 (log S)², take a power of
two Q with 8 log S ≤ Q < 16 log S and the pool

  { 2ᵇ : 2ᵇ ≤ Q } ∪ { q·2ᵇ : q an odd prime ≤ 2Q − 1, 2ᵇ ≤ Q }.

All pool elements are at most Q(2Q − 1) < 512 (log S)²; this is where the exponent 2 comes from.
With N₀ = Q·∏q, the sums Σ N₀/d over subsets of the pool take at least p consecutive integer
values, hence all residues modulo p, and the subsets can be taken with Σ 1/d ≤ 4. For smaller odd p
the powers of two up to p suffice. Multiplying a chosen set by a large power of two makes its
reciprocal sum small.

**Step 5: the total is less than 2.** Adding up these costs over all primes and powers gives
Σ_{n∈B} 1/n < 3/2. So T + 1 is a positive multiple of L_S and is less than 2 L_S. Hence
T + 1 = L_S, which is the exact identity in Step 2.

**Step 6: every fraction, not only 1 − 1/L_S.** Steps 3 to 5 work for any target: for r ≥ e¹⁰⁰⁰
and every integer a with L_r/2 < a ≤ L_r, the fraction a/L_r is a sum of distinct unit fractions
whose denominators divide L_r and are at most H₀(r) = r·⌊1000 (log r)²⌋. Call this property AF(H₀).

**Step 7: the construction feeds itself.** Suppose AF(H) holds at all large scales. Given S, put
r = ⌈200 log S⌉, so that L_r > 2S, and D = H(r). For a prime p with D < p ≤ S and a residue u modulo
p, choose a in (L_r/2, L_r] with a ≡ u·L_r (mod p); this is possible because L_r/2 > p. AF(H) at
scale r writes a/L_r as Σ 1/k with distinct k ≤ D < p, so Σ 1/k ≡ u (mod p) and Σ 1/k ≤ 1. These
sets replace the pool of Step 4, with all multipliers at most D instead of 512 (log S)². Steps 3
and 5 go through unchanged (odd primes p ≤ D still use powers of two) and give AF(H′) at scale S
with H′(S) = S·H(⌈200 log S⌉). Starting from H₀ and applying this k times gives heights

  H_k(S) ≤ C_k · S · log S · log log S ⋯ log^(k) S · (log^(k+1) S)².

Step 1 with N = H_k(S) gives the theorem for depth k. Each application trades one factor
(log^(j) S)² for log^(j) S · (log^(j+1) S)².

In `Solution/Base.lean` these steps are: `UniformInterval` and `hStruct_from_UniformInterval` (Step 4),
`poolOracle_of_hStruct` (Step 4, scaled), `stageInvariant_primesLE` (Step 3),
`totalCost_lt_three_halves` and `poolOracle_assembly` (Step 5),
`exactSmoothHeightBound_phaseMix_unconditional` (Step 2) and
`delta_rate_log2_of_smooth_covering` (the reduction in Step 1). Some earlier conditional variants
of these statements remain in the file; the compared theorems have no unproved hypothesis.

In `Solution.lean`: `arbitraryFractionAt_baseOracle_endpoint` (Step 6), `ResiduePool`,
`poolOracle_of_residuePool` and `totalCost_newCostAll_lt_three_halves` (Step 7, one application),
`nextH`, `iterH` and `AFH_nextH` (the iteration), `delta_le_weight_bound` and
`eventually_weight_le_iterLog_prod` (the sizes), `delta_le_iterLog_bound` (the theorem).

## Files

- `Challenge.lean`: the statement (Mathlib only). `Erdos311.delta` is copied unchanged from
  `FormalConjectures/ErdosProblems/311.lean`. `Erdos311.iteratedLog`
  is defined there by recursion. Compared theorems: `Erdos311.delta_le_exp_neg_div_iteratedLog`
  (all depths) and `Erdos311.delta_le_exp_neg_div_log_mul_log_log_sq` (the case k = 1).
- `Solution/Base.lean`: Steps 1 to 5 (7,797 lines). `Solution.lean`: Steps 6 and 7 and the
  compared theorems (5,360 lines).
- `figure/`: the figure, the script that computes δ(N) for N ≤ 36, and the script that draws it.
- `LITERATURE.md`: literature check and novelty verdict.
- `CHECKS.md`: every check run on this package.

## Fidelity of the statement

- `delta N` is an infimum over the non-zero values |1 − Σ 1/n|. The set is finite and contains 1
  (from A = ∅), so the infimum is a minimum and the bound is not vacuous.
- Erdős and Graham also required that A contain no S with Σ_{n∈S} 1/n = 1. The Erdős Problems site
  states that the two versions are equivalent (V. Kovač). The sets built here have sum below 1, so
  they satisfy the extra condition anyway. This remark is not part of the compared theorem.
- `Real.log` is the natural logarithm. The constants c and N₀ exist but are not named in the
  theorem; the proof uses S ≥ e¹⁰⁰⁰ at the innermost level, so N₀ is astronomically large and
  grows very fast with k.
- `iteratedLog j N` is `Real.log` applied j times to N. `Real.log` of a non-positive number is a
  junk value, but for fixed k and N ≥ N₀ all the iterated logarithms that occur are large and
  positive, so the denominator is the intended one.
- The statement is for each fixed k. Nothing uniform in k is claimed.

## Review status

The proof was machine-checked by the Lean kernel and by two independent kernels. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`; it uses no `sorry` and no `native_decide`. No human
has read the proof line by line. The account above was written from the Lean source by the packaging
assistant.

## Limitations

- Upper bound only; nothing is proved about a lower bound or about a limit of −log δ(N)/N.
- The bound is not claimed to be best possible. No uniform statement in k (for example with the
  iterated logarithm function log*) is proved.
- The constants are not optimised and the bound says nothing for N of practical size.
- The literature check could not read every relevant source (LITERATURE.md).

## AI involvement

The Lean proof was produced by an autonomous multi-agent system of large language models (served
locally under the aliases `grange-1` and `holonyak-2`), designed and operated by the author, working
with the Lean compiler. The port to Lean v4.37.0 and the module system, and this packaging, were
done with an AI coding assistant.

Author and maintainer: Miles Bimrose.

## Credits

- Problem: P. Erdős and R. L. Graham (1980); T. F. Bloom's Erdős Problems site, Problem 311.
- Formal definition: the Formal Conjectures project (Apache 2.0).
- Previous upper bound: Quanyu Tang (2026), building on Y. P. Liu and M. Sawhney (2024). The plan
  that led to this proof started from their Lemma 4.1; the final proof does not use it.
- Built on Mathlib.
