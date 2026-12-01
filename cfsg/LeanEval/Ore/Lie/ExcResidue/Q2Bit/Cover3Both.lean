module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover3.Final
public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC

/-! `SL₃(2)`: every element is `P f P⁻¹ · Q f^ε Q⁻¹`, `ε = ±1`. -/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Cover3

lemma S3_mul : bitMat 3 S * bitMat 3 Si = 1 := by decide +kernel
lemma S3_mul' : bitMat 3 Si * bitMat 3 S = 1 := by decide +kernel

theorem cover3 (A : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 3) (ZMod 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * slOfInv _ _ S3_mul S3_mul' * P⁻¹ * (Q * (slOfInv _ _ S3_mul S3_mul') ^ ε * Q⁻¹) :=
  cover_generic (by norm_num) _ _ S3_mul S3_mul' sound A

end CFSG.LeanEval.Ore.ExcResidue.Q2Cover3
