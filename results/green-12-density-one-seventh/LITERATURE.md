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
   unrestricted question is open. (We first took this for the lowest earlier threshold; see the
   correction below.)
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

## Correction of 26 December 2026: earlier work this check missed

The check above was wrong in its conclusion. On 26 December 2026 we read the following.

11. **G. H. Liu, repository GaryHaoyuLiu/green-12** (GitHub). Read: README, commit history, the
    audit files; the Lean projects are zip archives that we have not unpacked or rebuilt. GitHub
    gives the repository's creation as 15 December 2026, 15:43 UTC. The first commit (24d63a1,
    dated 16 December 2026, 00:18 UTC) contains a Lean project and an 11-page manuscript for
    **density at least 1/7** (`G12.green12_one_seventh`), and 10/77. Commits of 16 December add
    1/8 (11:19 UTC), 16/129, 4/33, 3/25, 5/43, 4/35, 1/9 and **2/19** (13:12 UTC), and all abelian
    groups of order at most 640. The last commit (44746c0) is dated 17 December 2026, 11:17 UTC.
    Commit dates are set by the author; GitHub's own push records for 16 and 17 December agree
    with them. The repository states that it makes no claim of priority. **This is earlier than
    our proof (24 December 2026) and stronger.**
12. **A. R. Pullagurla**, "Green's Problem 12 on Möbius-ladder counts holds at density at least
    4/39 and in all abelian groups of order ≤ 800 (computer-assisted)", Zenodo record 25652581,
    26 December 2026. Read: the record's description only. Claims density at least 4/39, following
    Liu's proof of 2/19. Not checked by us. Its background section also lists **Yi Yu** (10/17 and
    9/20, doi:10.5281/zenodo.24740272 and doi:10.5281/zenodo.24894846) and an earlier record of the
    same author (doi:10.5281/zenodo.25425806); second-hand, not read by us.

Why the check missed source 11: the repository has no description, and our GitHub search by the
problem's name did not return it.

## Conclusion

**The 1/7 threshold is not new.** Liu's Lean proof of the same statement is eight days earlier and
his repository reaches 2/19; a preprint claims 4/39. What this package contains is a second Lean
proof of the 1/7 case, written without reference to Liu's work as far as our records show, and
stated against the Formal Conjectures file. We claim no priority. The earlier text of this file
said "We found no proof of the inequality for densities below 1/4"; that described our search, and
the search was incomplete.
