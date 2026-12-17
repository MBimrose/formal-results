# Literature check: spherical 8-designs in four dimensions with fewer than 96 points

Question: is a spherical 8-design on the unit sphere S³ ⊂ ℝ⁴ with 95 points (or any number
below 96) known? Search done in December 2026. For each source we give what we read and what it
says. "Full" means we read the whole text; "partial" means we read the relevant section;
"snippet" means we saw only a search-engine summary or a bibliographic record.

## Sources

1. **OEIS A076870**, "Smallest number of points in a spherical n-design in four dimensions"
   (N. J. A. Sloane, Nov 25 2002). https://oeis.org/A076870. Read: full entry.
   Data 1, 2, 5, 8, 20, 24, 42, 48, 96 (offset 0), so a(8) = 96. Comment: "Most of these values
   are just conjectures." Reference: R. H. Hardin and N. J. A. Sloane, in preparation. No other
   links besides the b-file.

2. **N. J. A. Sloane, R. H. Hardin and P. Cara, "Spherical Designs in Four Dimensions"
   (extended abstract)**, Proc. 2003 IEEE Information Theory Workshop (ITW 2003), Paris,
   31 March – 4 April 2003, pp. 253–258, doi:10.1109/ITW.2003.1216742.
   Read: full, twice: the authors' free copy https://neilsloane.com/doc/paris2.pdf (dated
   16 February 2003; linked from http://neilsloane.com/gosset/, whose relative link
   `gosset/paris2.pdf` returned an empty file in December 2026), read by us, and the IEEE copy
   supplied by the repository owner, read by the coordinator; the quotations below agree in
   both. This is the
   source of the values in A076870. What it says:
   - Abstract: "A preliminary report on our investigations into the existence of spherical
     t-designs on the unit sphere Ω4 in 4-dimensional Euclidean space. Tables are given of the
     putatively best t-designs with up to 100 points."
   - Table 1, "Conjectured values of τ4(N), the largest t for which an N-point configuration on
     the sphere in 4 dimensions forms a spherical t-design", gives "lower bounds for τ4(N)":
     N = 95: τ4 = 7 (largest symmetry group found: order 38); N = 96: τ4 = 8 (in bold, group of
     order 6); N = 97, …, 100: τ4 = 8.
   - Section III: "It appears that spherical designs in four dimensions with strength t and N
     points exist if and only if" …, for t = 8: N ≥ 96. "For t = 2 this is known to be true from
     the work of Mimura, and for t = 3 from Bajnok and Boyvalenkov, Danev and Nikova. For t ≥ 4
     these are only conjectures."
   - Note (i): each table entry is backed by numerical coordinates for which the two sides of
     the design identity differ by less than 10⁻⁸.
   - Note (iv): the putative 8-design with N = 96 points has not been "beautified" (made exact);
     "The biggest group we have found for such a design has order only 6, with 16 orbits".
   - Theorem 3 (12 planes from the icosahedron) gives exact 12p-point designs of strength
     min(p − 1, 11); p = 9 gives an exact 8-design with 108 points. This is the smallest
     *proved* four-dimensional 8-design in the paper.
   - The authors warn that "some entries — especially the group orders — may change in the
     final version". We did not find a final version.
   So in this paper the 96-point 8-design is numerical only, and the existence of a 95-point
   8-design is conjectured to be false (τ4(95) = 7 is listed as the conjectured value).

3. **R. S. Womersley, "Spherical designs on S3"**,
   https://web.maths.unsw.edu.au/~rsw/Sphere/EffSphDes/S3SD.html (page last updated
   9 October 2017; accompanies Womersley, "Efficient spherical designs with good geometric
   properties", in Contemporary Computational Mathematics, Springer 2018, pp. 1243–1285).
   Read: full page (not the chapter). Numerical designs only ("within the limits of IEEE double
   precision"). For degree 8 the computed point set without extra constraints has N = 97; no
   symmetric degree-8 set is listed; degree 7 has N = 70 (unconstrained), N = 60 (symmetric)
   and the known regular set N = 48. The page claims no minimality and no lower bound.

4. **R. H. Hardin and N. J. A. Sloane, "New spherical 4-designs"**, Discrete Math. 106/107
   (1992), 255–264; http://neilsloane.com/doc/spher.txt. Read: abstract only. Concerns
   4-designs (in four dimensions: conjectured to exist exactly for N ≥ 20). Not about t = 8.

5. **R. H. Hardin and N. J. A. Sloane, "McLaren's improved snub cube and other new spherical
   designs in three dimensions"**, Discrete Comput. Geom. 15 (1996), 429–441. Read: not read;
   known from citations. About S² ⊂ ℝ³. Its 36-point 8-design is on S², not S³.

6. **L. M. Haines, "Optimal designs for spherical harmonic regression"**, arXiv:2411.13356
   (Statistical Papers, 2025). Read: partial (the section citing Hardin and Sloane 1996). It says
   "For d = 4, spherical t-designs for t = 8 … the spherical 8-design has 36 points … three snub
   tetrahedra". Here d is the degree of the regression model and the sphere is S² in ℝ³, so this
   is not a counterexample to the S³ question. Recorded because a search engine summary
   misread it as a four-dimensional result.

7. **M. Gräf and D. Potts**, numerical spherical t-designs (fast spherical Fourier methods);
   https://www.tu-chemnitz.de/~potts/paper/designsS2.pdf and the 2009 preprint on sampling sets
   on SO(3) (https://www.tu-chemnitz.de/mathematik/preprint/2009/PREPRINT_08.pdf). Read:
   snippet. Their designs are on S² (and quadrature on SO(3) ≅ S³/{±1}); we found no list of
   point counts for S³ designs of strength 8 there.

8. **E. Bannai and E. Bannai, "A survey on spherical designs and algebraic combinatorics on
   spheres"**, European J. Combin. 30 (2009), 1392–1425. Read: snippet (bibliographic records
   only); the full text was not accessible to us. We cannot say what it lists for S³, t = 8.

9. **H. Cohn, J. H. Conway, N. D. Elkies and A. Kumar, "The D4 root system is not universally
   optimal"**, Experiment. Math. 16 (2007), arXiv:math/0607447. Read: snippet. About energy
   minimisation for 24 points on S³; it cites Sloane–Hardin–Cara. Not about 8-designs.

10. **B. Bajnok**, constructions of spherical designs (e.g. "Construction of spherical
    t-designs", Geom. Dedicata 43 (1992); "Constructions of spherical 3-designs", Graphs
    Combin. 14 (1998)). Read: not read (known from the citations in source 2 and from
    arXiv:2404.15544). Low-strength (t = 2, 3) existence results; nothing for t = 8 with
    N < 96 was reported in the sources that cite them.

11. **Recent arXiv work on S³ designs** found by search: "Classification of 24-point spherical
    5-designs on S³" (arXiv:2612.03094), "Designs related through projective and Hopf maps"
    (arXiv:2310.12091), "Constructing spherical designs using tight t-fusion frames"
    (arXiv:2601.17294), "Constructions of spherical 3-designs" (arXiv:2404.15544). Read:
    snippet. They cite Sloane–Hardin–Cara for t ≤ 7 configurations; none of the snippets reports
    an 8-design on S³ with fewer than 96 points.

12. **lefttosolve review issue #293827** (github.com/lefttosolve2/open-math-agents, opened
    14 December 2026). Read: full (summary of the page). This is a public review of the proof
    packaged here, written by the site's reviewers, not by us. It reports an independent numerical
    check (95 points, minimum distance about 0.5158, moment discrepancy of the rounded witness
    about 10⁻³⁰) and says no earlier construction with 95 or fewer points was found. It is not an
    independent prior source.

## Delsarte–Goethals–Seidel bound

For a spherical t-design with t = 2e on S^(d−1) ⊂ ℝ^d the Fisher-type bound of Delsarte,
Goethals and Seidel (1977) is

  N ≥ C(d+e−1, d−1) + C(d+e−2, d−1).

For d = 4, t = 8 (e = 4): N ≥ C(7,3) + C(6,3) = 35 + 20 = 55. (This is the dimension of the
space of polynomials of degree ≤ 4 restricted to S³.) Equality would be a tight 8-design, which
does not exist in ℝ⁴ (Bannai–Damerell 1979/80: tight t-designs with d ≥ 3 need
t ∈ {1, 2, 3, 4, 5, 7, 11}; standard result, not re-read for this check). Improvements of the bound by linear programming
(Yudin and others) exist; we did not compute them. So the known lower bound is well below 95, and
the true minimum a(8) lies somewhere between 56 and 95 as far as we know.

## Verdict

**New as far as we could establish.** The only source that tabulates four-dimensional designs
by size (Sloane–Hardin–Cara 2003, and A076870 taken from it) conjectures that 8-designs in four
dimensions exist exactly for N ≥ 96 and lists τ4(95) = 7. The only public numerical library for
S³ (Womersley, 2017) has 97 points for degree 8. We found no source, before the lefttosolve
review of this very proof, with an 8-design on S³ with fewer than 96 points, and no source that
proves the existence of any 8-design on S³ with fewer than 108 points rigorously (108 is the
smallest exact construction in source 2, Theorem 3 with p = 9).

What we could not read: the Bannai–Bannai survey (full text), Hardin–Sloane 1996 (full text),
Gräf–Potts (S³ tables, if any), the Bajnok papers, the full Womersley 2018 chapter, and
literature behind paywalls generally. We did not search MathSciNet or zbMATH (no access).
A specialist (for example the authors of source 2 or of source 3) would be the right person to
confirm novelty; we have not contacted anyone.
