module

public import LeanEval.Ore.Lie.PSL.SmallField.RegConj

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K]

/-- `A - 1` has rank exactly one (e.g. `A` is a transvection). -/
@[expose] def RankOne {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ a b : Fin n → K, a ≠ 0 ∧ b ≠ 0 ∧ A - 1 = vecMulVec a b

/-- Hypothesis of the induction: `A` invertible, `A - 1` not of rank one, and (above dimension 3)
`A ≠ 1`. -/
@[expose] def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit A.det ∧ ¬ RankOne A ∧ (3 < n → A ≠ 1)


end CFSG.LeanEval.Ore.F2
