module

public import Mathlib.Data.Nat.Totient

/-!
# Erdős Problem 409, part (i): the iteration `n ↦ φ(n) + 1`

This is the statement of record. It restates, with Mathlib-only imports, the declarations
`Erdos409.erdos_409.parts.i.answer` and `Erdos409.erdos_409.parts.i` from
`FormalConjectures/ErdosProblems/409.lean` in google-deepmind/formal-conjectures (the
`@[category ...]` and `@[AMS ...]` attributes of that library are omitted; they carry no
mathematical content).

Reference: <https://www.erdosproblems.com/409>.

For `n > 0`, iterating `n ↦ φ(n) + 1` (with `φ` Euler's totient) eventually reaches a prime,
because the map strictly decreases every composite `n ≥ 2` and maps `1` to the prime `2`.
The question asks how many iterations are needed. In this formal version the answer is a
function `erdos_409.parts.i.answer : ℕ → ℕ` whose value is left open here (`sorry`) and is
supplied by the Solution; the theorem says that `answer n` is the least number of iterations
after which the iterate is prime.

Read the README of this project before drawing conclusions: any function that computes the
iteration count, including the recursive definition of the count itself, satisfies this
statement. It does not capture the asymptotic question Erdős asked.
-/

@[expose] public section

open scoped Nat

namespace Erdos409

/-- The number of iterations of `n ↦ φ(n) + 1` that are needed, starting from `n`, before a
prime is reached. Its value is left unspecified in this Challenge (`sorry`); the Solution
supplies a value, and Comparator checks it against the theorem below. -/
def erdos_409.parts.i.answer (n : ℕ) : ℕ := sorry

/-- For every `n > 0`, `erdos_409.parts.i.answer n` is the least `i` such that the `i`-th
iterate of `m ↦ φ(m) + 1`, started at `n`, is prime. -/
theorem erdos_409.parts.i (n : ℕ) (hn : 0 < n) :
    IsLeast { i | (φ · + 1)^[i] n |>.Prime } (erdos_409.parts.i.answer n) := by
  sorry

end Erdos409
