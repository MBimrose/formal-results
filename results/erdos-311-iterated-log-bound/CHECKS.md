# Checks

All checks were run on 23 December 2026 on a shared server, pinned to 30 cores, with Lean v4.37.0
and Mathlib v4.37.0 (the commit in `lake-manifest.json`).

| Check | Result |
|---|---|
| Compile `Challenge.lean` | pass; two `sorry` warnings, as intended |
| Compile `Solution/Base.lean` and `Solution.lean` | pass; 0 errors, linter and deprecation warnings only |
| `#print axioms` for both compared theorems | `[propext, Classical.choice, Quot.sound]` |
| `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` in the two solution files | none |
| `tools/verify_comparator.sh` (Comparator in the bubblewrap sandbox, both theorems) | "Your solution is okay!"; con-ron accepted 33,504 declarations, nanoda and the Lean kernel accept |
| `tools/check_sources.py` | PASS (0 errors, 0 warnings) |
| `tools/validate_metadata.py` | PASS (result_origin=original, 0 errors, 0 warnings) |
| `figure/compute.py` against the public table backlands420/erdos-311-delta-table | δ(N) agrees for all 35 values N = 2, …, 36 |

SHA-256 of the checked files:

- `Challenge.lean`: `32b1074f6f988a9d8c34ca05729519153f0338d9c9bebacc589369e4b43d9ea3`
- `Solution.lean`: `f999fde6f7ebfa55ff940a3497db2d10b910548cc76efd839c7c787d23facfc0`
- `Solution/Base.lean`: `5ae6b32df229aa67258dfbad57712737861d7a023a80d0e65753f52c08dc141c`

The proof was first compiled by the proving system with Lean v4.33.1 against the Formal Conjectures
checkout (source file SHA-256 `f08d2f71a04237168ee7bc735a4115c6c00c73fd03d7a75d5082cac232e49193`,
13,067 lines). The port to v4.37.0 split it into two modules, renamed five Mathlib lemmas, closed
one namespace, removed internal labels from comments, and added the two compared theorems, which
restate the final theorem with the iterated logarithm of `Challenge.lean`.

Mathlib was shared with another project in the same repository through a symlink to an existing
download. Palomar's own mechanical preflight runs from this repository's GitHub Actions on the
submitted commit.

The numerical check concerns the figure only; it is not part of the proof.
