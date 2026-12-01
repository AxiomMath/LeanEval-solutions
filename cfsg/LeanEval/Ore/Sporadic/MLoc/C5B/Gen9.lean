module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen8
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic

/-!
# C(5B), generic VIII: `7 ∤ |GL_d(3)|` for `d < 6`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open Matrix

/-- `7` does not divide `|GL_d(𝔽₃)|` for `d < 6` (finite check). -/
theorem not_seven_dvd_card_GL_three (d : ℕ) (hd : d < 6) :
    ¬ 7 ∣ Nat.card (GL (Fin d) (ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Matrix.card_GL_field (𝔽 := ZMod 3) d
  rw [h, ZMod.card]
  interval_cases d <;> decide

end CFSG.LeanEval.Ore.M.C5B
