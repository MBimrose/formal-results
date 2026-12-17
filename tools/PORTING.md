# Porting a single-file proof to a Palomar result project

Our earlier proofs were written as single files for Lean v4.33.1 with a matching Mathlib
revision, importing a statement module (`FormalConjectures.*` or `OMAStatements.*`) and
ending in one of

```lean
theorem OMA.solution : type_of% @X := ...                    -- proof
theorem OMA.disproof : ¬ (type_of% @X) := ...                -- refutation
theorem OMA.solution : X.answer = OMA.answer → type_of% @X   -- statement with an open `answer`
```

A Palomar project needs Lean ≥ v4.35.0-rc2, the module system in every `.lean` file, a
Mathlib-only Challenge, and a Solution that declares the compared theorems under the same
names. This repository uses **Lean v4.37.0 with Mathlib tag `v4.37.0`** (commit
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`), the pin of PalomarTemplate and inside Palomar's
Verso rendering window (v4.36.0, v4.37.0-rc2, v4.37.0 on 2026-12-16).

## Steps

1. `tools/package_result.py --id <id> --file <file.lean> --slug <slug>` writes the skeleton
   (see its docstring). For the `answer` form, finish the Solution by hand (step 4).
2. **Challenge.** Read it. It must state exactly the source statement. Remove the site's
   template text from the module docstring, write a proper account of each definition, and
   for a refutation check that the negated statement is the advertised claim (better: state
   the positive content, for example "there is a 95-point spherical 8-design", as the compared
   theorem, and keep the negation as a second compared theorem).
3. **Build:** `lake build` in the project (the package tool links `.lake/packages` to the
   shared Mathlib of `results/erdos-409-part-i`; otherwise run `lake exe cache get` first).
   Fix breakages from the Lean/Mathlib update (table below).
4. **`answer` form.** Do not keep `OMA.answer` plus an implication. In the Challenge, keep
   `def X.answer ... := sorry` and the theorem as stated by the source, and list `X.answer` in
   `definition_names` of `comparator.json`. In the Solution, define `X.answer` itself with the
   value of `OMA.answer` and prove the theorem directly (as in `results/erdos-409-part-i`).
   Explain in the README why the supplied value is non-trivial; if it is not (as in 409), do
   not submit.
5. **Checks:** `tools/check_sources.py results/<slug>`,
   `tools/validate_metadata.py results/<slug>/formalization.yaml`, the axiom probe
   (`package_result.py --build` does it), and `tools/verify_comparator.sh results/<slug>`.
6. Long files: split above 10,000 lines into modules (`Solution/Part1.lean`, ...). Each
   module needs the `module` header; the declarations other modules use must be `public`
   (and definitions whose bodies are unfolded elsewhere need `@[expose]`), and the import of a
   module whose declarations appear in public signatures must be `public import`.

## Module system: what changes

| v4.33.1 single file | Module (v4.37.0) |
|---|---|
| `import Mathlib` | `module` as the first command, then `public import Mathlib` (or the specific modules). |
| Everything is public. | Declarations are private to the module unless in a `public section` or marked `public`. The compared declarations must be public: Challenge and Solution use `@[expose] public section` around the statement definitions, and the compared theorem is in a `public section` or declared `public theorem`. Proof lemmas can stay private. |
| Definition bodies visible everywhere. | Without `@[expose]` other modules see only the type of a public `def`. Statement definitions are under `@[expose]` so that a Solution split into several modules can unfold them. |
| A public `def` may mention anything. | A public declaration's *signature* (and, under `@[expose]`, its body) cannot refer to private declarations. Proof helpers that a public definition's body needs (for example the data tables of a computational proof) must be made public too or the definition must not be exposed. |
| `type_of% @X` refers to the imported statement. | The statement now lives in the same file (Solution re-declares it), so `type_of% @X` would be circular: the package tool replaces it with a private `abbrev OMA.Target` of the statement. |

## What broke in the test port (Erdős 409 (i), 116 lines)

Compiling the original file unchanged on v4.37.0 with `import Mathlib` (statement inlined)
fails in exactly one place; everything else is restructuring for Palomar.

| Change | Why | Fix |
|---|---|---|
| `simp at hb` no longer closes `hb : Nat.Prime 1` | `simp` no longer uses `Nat.not_prime_one` there in this Mathlib | add `exact Nat.not_prime_one hb` |
| `Set.mem_ofPred_eq` | still the current name (`Set.mem_setOf_eq` is now deprecated in its favour); do not "modernise" it backwards | keep |
| `norm_num` could not prove `Nat.Prime 2` with narrow imports | the `Nat.Prime` norm_num extension lives in `Mathlib.Tactic.NormNum.Prime` | `import Mathlib.Tactic.NormNum.Prime` in the Solution (a private import is enough) |
| `OMA.answer` + `OMA.solution : X.answer = OMA.answer → type_of% @X` | Comparator compares declarations by name; an implication is not the Challenge theorem | define `X.answer` itself in the Solution, prove `X` directly, list `X.answer` in `definition_names` |
| `import FormalConjectures.ErdosProblems.«409»` | Challenge may import only Mathlib (and Tau Ceti/CSLib) | restate the two declarations; drop `@[category]`/`@[AMS]` attributes |
| no `module` header | Palomar requires the module system in every `.lean` file | `module`, `public import`, `@[expose] public section` |

Timings on our build server (30 pinned cores, nice 10, a heavily loaded machine): first `lake exe cache get` including the
Mathlib clone and the build of the cache tool about 35 min (the box was loaded); download and
unpacking of the 9,211 cache files 23 s; `lake build` of Challenge + Solution 2.9 s; axiom
probe 2.2 s; `lake comparator` (Lean kernel, NanoDa, con-ron) 11.6-15.7 s on the built
project, 88 s from a fresh `git clone` (clean `.lake/build`, Mathlib packages hard-linked).

The package tool was also run, without manual edits, on two other site results (a 332-line
refutation and a 30-line proof): both built on v4.37.0 as modules with no source change, had
standard axioms, and passed Comparator (about 10 s build + 20-40 s Comparator each). On a
formal-conjectures-based refutation that checks a 197-element table with `decide +kernel`, the
generated Challenge was correct and the Solution elaborated without module errors, but the
kernel check did not finish within 25 min (the v4.33.1 check had taken 321 s); the run was stopped
and the slowdown was not investigated. Expect kernel-heavy `decide` proofs to need attention.

## Host notes (our RHEL build server)

- `lake exe cache get` fails with curl exit code 77 ("error adding trust anchors from
  /etc/ssl/certs/ca-certificates.crt"): this RHEL host keeps its CA bundle at
  `/etc/pki/tls/certs/ca-bundle.crt`. Export `CURL_CA_BUNDLE` and `SSL_CERT_FILE` with that
  path before `lake exe cache get`.
- `lake comparator` sandboxes the Solution build with bubblewrap, binding `/` recursively. One
  run failed with "bwrap: Can't bind mount /oldroot/ on /newroot/: Unable to remount
  recursively ...: No such file or directory", most likely an autofs mount (NFS `/home`)
  expiring during the bind; the next runs passed. Retry before using
  `COMPARATOR_EXTRA_ARGS=--inadvisably-no-sandbox` (that flag makes the run untrustworthy by
  Comparator's own account; acceptable only for our own code).
- Comparator assumes a clean project (no `.lake/build`); Palomar always starts clean. A local
  run on a used project is a good indication, not the same check.
