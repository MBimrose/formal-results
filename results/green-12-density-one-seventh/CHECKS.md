# Checks

All checks were run on 24 December 2026 on a shared server, pinned to 30 cores, with Lean v4.37.0
and Mathlib v4.37.0 (the commit in `lake-manifest.json`).

| Check | Result |
|---|---|
| Compile `Challenge.lean` | pass; one `sorry` warning, as intended |
| Compile `Solution.lean` | pass; 0 errors, linter and deprecation warnings only |
| `#print axioms Green12.green_12_of_density_ge_one_seventh` | `[propext, Classical.choice, Quot.sound]` |
| `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `#exit`, `set_option`, `macro`, `notation` in `Solution.lean` | none |
| `tools/verify_comparator.sh` (Comparator in the bubblewrap sandbox) | "Your solution is okay!"; con-ron accepted 45,707 declarations, nanoda and the Lean kernel accept |
| `tools/check_sources.py` | PASS (0 errors, 0 warnings) |
| `tools/validate_metadata.py` | PASS (result_origin=original, 0 errors, 0 warnings) |

SHA-256 of the checked files:

- `Challenge.lean`: `663feb32c4fbcb3e62f96f5a10fe61a6c26b615fb90532fcce6c79a599fa471c`
- `Solution.lean`: `fe8ddb6b5e53463465181f379425e2b03a93e5b5e8c4ba9bd615a249673f2b4b`

The proof was first compiled by the proving agents as a single file importing Mathlib (source
file SHA-256 `41b05c16c12312616a8398d4a1fe52698766427443ae6390cfd5e4db8ad13ca1`, 5,327 lines). The
port added the module header and the compared theorem, replaced one Mathlib lemma by its current
name (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`), and removed internal labels from three comments.

Mathlib was shared with another project in the same repository through an existing download.
Palomar's own mechanical preflight has not been run; it runs from GitHub Actions on a submitted commit.

The figure is a diagram of the statement and of earlier results; it involves no computation.
