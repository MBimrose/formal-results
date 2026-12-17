# Checks

All checks were run on 16–17 December 2026 on a shared server (load average about 110–120),
pinned to 30 cores with `taskset -c 142-171 nice -n 10`, with Lean v4.37.0 and Mathlib v4.37.0
(commit b19a33db3379b26e9dd8e640ee93c4f0548fca0a). Times are wall-clock and depend strongly on
the load of the machine.

| Check | Result | Time |
|---|---|---|
| `lake build Challenge` (first build in a new working tree) | pass; 2 `sorry` warnings, as intended | 371 s for the module (659 s with lake start-up) |
| `lake build Solution` | pass; 0 errors, 46 linter/deprecation warnings (unused simp arguments, `<;>` style, deprecated `if_pos`/`if_true` names) | 224 s for the module |
| `lake build` (all targets, cached) | pass | 4 s |
| `#print axioms SphericalDesign.exists_spherical_8_design_card_95` | `[propext, Classical.choice, Quot.sound]` | 6 s (both) |
| `#print axioms SphericalDesign.minDesignSize_eight_le_95` | `[propext, Classical.choice, Quot.sound]` | (same run) |
| `sorry` / `native_decide` / `axiom` / `implemented_by` / `extern` in Solution.lean | none | — |
| `tools/verify_comparator.sh` (Comparator in the bubblewrap sandbox; no `--inadvisably-no-sandbox`) | "Your solution is okay!"; con-ron kernel accepted 40,359 declarations, nanoda kernel and the Lean kernel accept; first attempt, no retry needed | 1,151 s |
| Fresh clone of the branch, then `lake build` (Mathlib packages shared through a symlink to an existing download, not fetched again) | pass | 1,022 s (Solution module 1,016 s; the machine was busier than for the first build) |
| `tools/check_sources.py` | PASS (0 errors, 0 warnings) | 0.2 s |
| `tools/validate_metadata.py --taxonomies …` | PASS (result_origin=original) | 0.05 s |
| formalization.yaml against the upstream v0.4 JSON schema | 0 errors | 0.1 s |
| `python3 check_design95.py design95.txt` | 95 points; max moment error over all 495 monomials of degree ≤ 8: 4.1 · 10⁻³⁰; max norm defect 1.3 · 10⁻²⁸; min distance 0.5158 | 0.1 s |

Compared declarations (comparator.json): `SphericalDesign.exists_spherical_8_design_card_95`
and `SphericalDesign.minDesignSize_eight_le_95`; permitted axioms `propext`, `Quot.sound`,
`Classical.choice`.

Numerical check against the certified radius: the proof certifies a residual
|Fᵢ(c)| ≤ 10⁻²² for the 71 equations at the rational centre c, and an exact design within
250 · 10⁻²⁰ = 2.5 · 10⁻¹⁸ of c in each coordinate. The independent script measures a much
smaller defect at c (4.1 · 10⁻³⁰ in the moments), consistent with the certificate. The script
checks the numbers only; it is not part of the proof.
