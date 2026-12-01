module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Cube-free natural numbers

A copy of the challenge's `Nat.IsCubeFree` (from `ChallengeDeps`), under the name
`Nat.IsCubeFree'` so that the library can be a module importing no trusted file. The two
predicates are definitionally equal; `Submission.lean` bridges them.
-/

/-- A natural number `n` is cubefree if it is not divisible by `k ^ 3` for `k ≠ 1`. -/
def Nat.IsCubeFree' (n : ℕ) : Prop := ∀ k, k ^ 3 ∣ n → k = 1
