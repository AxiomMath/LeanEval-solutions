module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# split_two: the exceptional classes predicate
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

/-- The two exceptional classes of `GL₆(𝔽₂)`. -/
@[expose] def Exc2 {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  N = 6 ∧ (A * A + A + 1 = 0 ∨ ((A - 1) * (A - 1) = 0 ∧ (A - 1).rank = 3))

end CFSG.LeanEval.Ore.GLCore
