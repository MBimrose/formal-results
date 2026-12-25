# Literature check: density thresholds for Green's Problem 12

Question: is the inequality of Green's Problem 12 known for all sets of density α ≥ 1/7 in all
finite abelian groups, or for a lower threshold? Search done on 24 December 2026 (late evening, US
Central time). "Full" means we read the whole text; "partial" the relevant part; "second-hand"
means we know it only from another source.

## Sources

1. **B. Green, "100 open problems"**, Problem 12. Second-hand (through sources 2 and 6). States the
   question and calls it an unknown instance of Sidorenko's conjecture.
2. **Formal Conjectures, `FormalConjectures/GreensOpenProblems/12.lean`** (Google DeepMind). Read:
   full. States the problem as open, with no proof. Our statement adds one hypothesis to it.
3. **solved-conjectures project (C. Davis), `results/green-12-abelian-mobius-ladder`**, GitHub
   repository 1337isnot1337/solved-conjectures, 12 to 24 December 2026. Read: README,
   FORMALIZATION.md and the tracking issue 1414 in full; QUARTER.md second-hand, through the working
   notes of our proof. **Quarter-density theorem:** Sidorenko's inequality for the odd Möbius ladders
   for every biregular host of density at least 1/4; a written proof, not formalized. Also a spectral
   theorem (all non-trivial Fourier coefficients at most 7α²/10) and a low-moment bound, both
   formalized in Lean on 24 December 2026, and a rooted bound. The project states that the
   unrestricted question is open. **This is the lowest earlier density threshold we found.**
4. **H. Peng and Y. Wu**, "Operator positivity, fourth-moment and density bounds, and bridge
   inequalities for Sidorenko's conjecture on odd Möbius ladders", aiXiv:2612.03342 (10 December
   2026), and Zenodo records 25018435 and 25032663. Read: the abstract on the aiXiv problem page
   only. Sidorenko's inequality for kernels W ≤ 13/5 (density at least 5/13), or with E[W⁴] ≤ 17/16,
   and other restricted cases. Source of the rung operator.
5. **open-math-agents (LeftToSolve)**, pull requests 116782, 161350 and 171137. Second-hand, through
   source 3: a reduction of the full bound to two hypotheses, one proved in Lean there and one not.
6. **B. Rossman, "On Sidorenko's conjecture for bipartite Möbius ladders"** (note). Second-hand. A
   spectral approach; no density threshold for Green's question that we know of.
7. **J. Lee and B. Schülke, "Convex graphon parameters and graph norms"**, arXiv:1910.08454.
   Second-hand: K₅,₅ minus C₁₀ is not weakly norming. Conlon and Lee: its square is Sidorenko.
8. **Sidorenko-type inequalities for even subdivisions over finite abelian groups**,
   arXiv:2507.15723. Second-hand: abelian Cayley hosts, even subdivisions; the Möbius ladder is not one.
9. **Counterexamples to Sidorenko's conjecture** (OpenAI preprint of 23 September 2026; Zenodo
   25179458). Second-hand: other patterns (35 and 17 vertices). They do not concern this graph.
10. **Palomar registry**, queries "Green 12", "Green problem 12", "Sidorenko", "Mobius": no entry on
    this problem.

## Conclusion

We found no proof of the inequality for densities below 1/4. The search was by web search, GitHub
and the registry; it has gaps (we did not read sources 4 to 9 in full, and aiXiv and Zenodo were
searched only through source 3 and the aiXiv problem page). The solved-conjectures project is
active on this problem and may publish further results at any time.
