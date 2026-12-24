# Literature check: upper bounds for δ(N) (Erdős Problem 311)

Question: is δ(N) ≤ exp(−cN/(log N (log log N)²)), or anything of comparable strength, already
known? Search done on 23 December 2026 (evening, US Central time). "Full" means we read the whole text; "partial" means the relevant part;
"second-hand" means we know it only from another source.

## Sources

1. **Erdős Problems, Problem 311** (T. F. Bloom), https://www.erdosproblems.com/311.
   Read: the statement, the remarks and all eight comments of the discussion thread (the newest is
   of 3 July 2026). The remarks give the trivial lower
   bound, Kovač's observation that the two formulations agree, and Tang's bound
   δ(N) ≤ exp(−cN/(log N log log N)³) as the known upper bound.
2. **Q. Tang, "A note on Problem #311"**, 15 January 2026, unrefereed note on GitHub
   (QuanyuTang/erdos-problem-311-note). Read: full. Theorem 4.1 is the bound above. It strengthens
   Lemma 4.1 of source 3 by Fourier analysis. **This is the strongest earlier bound we found.** The
   final reduction, δ(N) ≤ 1/lcm(1, …, S) from an exact representation of 1 − 1/lcm(1, …, S), is the
   same as ours. The way the representation is found is different.
3. **Y. P. Liu and M. Sawhney, "On further questions regarding unit fractions"**, arXiv:2404.07113.
   Read: partial (introduction, Section 4). Lemma 4.1 represents s/t with denominators in a short
   interval up to N when t is S-smooth and S = cN(log N)⁻³(log log N)⁻⁴. It gives no bound for δ(N).
4. **BarkaszPeter / "Astra", erdos-311-reciprocal-subset-sums**, GitHub, 18 December 2026.
   Read: README and the summary on the erdosproblems.ai wiki (updated 22 December 2026). It claims,
   assuming a logarithmic determinant inequality formalized in an outside development, that −log δ(N)/N has no finite positive limit, which would answer the question of
   Problem 311 negatively. It leaves open whether the ratio tends to 0. We have not checked that claim. It states no upper bound for δ(N) of the
   kind proved here, and the theorem here is compatible with it.
5. **Denominators of Egyptian fractions.** Let D(a, b) be the smallest possible largest denominator
   in a representation of a/b. Bleicher and Erdős proved D(a, b) ≪ b(log b)²; Yokota (J. Number
   Theory 1986, 1988, and a later paper) lowered this to b(log b)^{1+o(1)}; source 3 improves it
   slightly. Read: second-hand, from source 3. These bounds concern denominators of size about b, so
   with b = lcm(1, …, S) they say nothing about δ(N). But the method is related: clear one prime at a
   time, using small multipliers that reach every residue modulo p. The theorem here reaches the same shape, log N times powers of iterated logarithms, for
   δ(N). We found no source that does this for δ(N).
6. **G. Martin, "Dense Egyptian fractions"** (math/9804045) and **"Denser Egyptian fractions"**
   (math/9811112). Read: partial. These also remove prime powers one at a time from a sum of unit
   fractions. The prime powers handled are at most x(log x)⁻²² in the second paper, and δ(N) is not
   discussed.
7. **Problem 317 (signed sums).** For signed sums Σ δ_k/k with δ_k ∈ {−1, 0, 1}, a mirror of the
   Erdős Problems site reports an upper bound 2^{−n (log log log n)^{1+o(1)}/log n} by Kovač and van
   Doorn for the least non-zero value. Read: second-hand. This is a stronger rate for a different
   quantity: signed sums near 0, not subset sums near 1. We found no transfer to δ(N) and did not
   prove that there is none.
8. **Numerical tables of δ(N)**: arhancanli/quantavane-erdos-results (N ≤ 60) and
   backlands420/erdos-311-delta-table (N ≤ 66), both on GitHub. Our values for N = 2, …, 36
   were compared with the second table and agree.

9. **Heuristic lower bound.** In the discussion thread of source 1, W. Sawin (July 2026, with
   M. Sawhney's earlier remarks) gives a heuristic that δ(N) ≥ exp(−O(N log log N / log N)) and an
   argument bounding any limit constant c. Read: full. These are lower bounds or heuristics and do
   not overlap with the theorem; they suggest that it is close to the truth.
10. **Formal Conjectures, pull request 6855** (merged): statement of Problem 311 with the trivial
    bounds (positivity, monotonicity, δ(N) ≥ 1/lcm, δ(N) < 1/N). No bound of the kind proved here.
11. **Palomar registry**, searched for "311" and "unit fraction" on 23 December 2026: no entry on
    δ(N).

We also searched the web, arXiv, Zenodo and GitHub for "Erdős 311" and for bounds of this shape,
and found no other upper bound.

## Verdict

**New as far as we could establish.** No source we found has an upper bound for δ(N) as strong as
exp(−cN/(log N)²), let alone the bound proved here.

What we could not read: the papers of
Bleicher–Erdős and Yokota, and anything behind a paywall. We did not search MathSciNet or zbMATH.
Nobody was contacted. The authors of sources 2 and 3 would be the right people to confirm novelty.
