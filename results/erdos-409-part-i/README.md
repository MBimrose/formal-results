# Erdős Problem 409 (i): the iteration count of n ↦ φ(n) + 1

> **Status: pipeline test. Not for registration.** This project is the first result packaged
> in this repository and was used to test the packaging and checking pipeline. In our own
> assessment it does not meet Palomar's research-interest requirement (see "Assessment" below)
> and it will not be submitted. It is kept as a worked example of the layout and the tools.

## What is proved

Let φ be Euler's totient function and let T(m) = φ(m) + 1. For n > 0 the sequence n, T(n),
T(T(n)), ... reaches a prime: T maps 1 to the prime 2, fixes no composite number, and
strictly decreases every composite n ≥ 2 (because φ(n) < n − 1 when n is composite).

Let c(n) be the least i such that T applied i times to n is prime (OEIS A039651). The Lean
development proves that c is the function

- c(0) = 0, c(1) = 1,
- c(p) = 0 for p prime,
- c(n) = 1 + c(φ(n) + 1) for composite n ≥ 2.

Formally: `Challenge.lean` states the theorem `Erdos409.erdos_409.parts.i` exactly as
google-deepmind/formal-conjectures does (file `FormalConjectures/ErdosProblems/409.lean`,
commit `9097e2f9`): for every `n > 0`, `erdos_409.parts.i.answer n` is the least `i` such that
the `i`-th iterate of `(φ · + 1)` from `n` is prime. The function
`erdos_409.parts.i.answer` is left as `sorry` in the Challenge and listed in `definition_names`
in `comparator.json`; `Solution.lean` supplies the recursive function above and proves the
theorem by strong induction on n.

## Relation to the Erdős problem

Erdős Problem 409 (https://www.erdosproblems.com/409) asks how many iterations of
n ↦ φ(n) + 1 are needed before a prime is reached, and asks further questions about which
primes are reached (parts (ii) and (iii)). The intended question is about the size of c(n),
for example its order of growth. The formal-conjectures library states the growth questions
separately (`erdos_409.parts.i.isTheta`, `isBigO`, `isLittleO`); they remain open and are
**not** addressed here. The formal statement proved here accepts any function that computes
c(n), and the recursion above is such a function, so the result does not advance the
mathematical problem.

Literature status: the recursion is folklore and follows directly from the definitions
(it is the definition used by OEIS A039651). We claim no novelty. We did not find, and did not
search for, any literature result on the growth of c(n) beyond the problem page.

## AI involvement

The proof was produced by an autonomous multi-agent system of large language models (served
locally under the aliases `grange-1` and `holonyak-2`) that writes Lean and checks it with the
Lean compiler. It was machine-checked by the Lean kernel. The port to Lean v4.37.0 and the
module system was also AI-assisted. No human mathematician reviewed the proof.
Author and maintainer of this formalization: Miles Bimrose, who designed and operates the
system.

## Gaps and limitations

- The asymptotic question that Erdős asked is not addressed (see above).
- Parts (ii) and (iii) of the problem are not addressed.
- The Challenge omits the `@[category ...]` and `@[AMS ...]` attributes of formal-conjectures,
  which depend on that library; they have no mathematical content.

## Assessment against Palomar's policy

Palomar's editorial review requires that the result "could plausibly warrant a research paper
or a serious research note". This one cannot: it is the definition of the iteration count,
restated as a recursion. Submitting it would be rejected, and should not be attempted.

## Checking locally

From the repository root (Lean is installed by elan from `lean-toolchain`):

```
(cd results/erdos-409-part-i && lake exe cache get && lake build)
python3 tools/check_sources.py results/erdos-409-part-i
python3 tools/validate_metadata.py results/erdos-409-part-i/formalization.yaml
tools/verify_comparator.sh results/erdos-409-part-i      # needs bubblewrap
```

Result on 2026-12-16 (Lean v4.37.0, Mathlib `v4.37.0`): build passes; `#print axioms
Erdos409.erdos_409.parts.i` gives `[propext, Classical.choice, Quot.sound]`; Comparator accepts
the Solution with the Lean kernel, NanoDa and con-ron, also from a fresh clone.

## Licence

Apache-2.0, see `LICENSE` at the repository root. The Challenge statement is adapted from
google-deepmind/formal-conjectures (Apache-2.0).
