module

public import CFSG.LieType.Chevalley.RankOneGaussian

/-!
# `SL₂` identities (u, v, H) used for the rank-one fields
-/

public section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LieType.Chevalley Matrix

variable {F : Type*} [Field F]

theorem uSL_add (a b : F) : uSL (a + b) = uSL a * uSL b :=
  SL2_ext (by simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_uSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

theorem vSL_add (a b : F) : vSL (a + b) = vSL a * vSL b :=
  SL2_ext (by simp [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

theorem uSL_zero : (uSL (0 : F)) = 1 :=
  SL2_ext (by simp [coe_uSL]) (by simp [coe_uSL]) (by simp [coe_uSL]) (by simp [coe_uSL])

theorem vSL_zero : (vSL (0 : F)) = 1 :=
  SL2_ext (by simp [coe_vSL]) (by simp [coe_vSL]) (by simp [coe_vSL]) (by simp [coe_vSL])

theorem HSL_mul (a b : Fˣ) : HSL (a * b) = HSL a * HSL b :=
  SL2_ext (by simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    (by simp [coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

theorem HSL_one : HSL (1 : Fˣ) = 1 :=
  SL2_ext (by simp [coe_HSL]) (by simp [coe_HSL]) (by simp [coe_HSL]) (by simp [coe_HSL])

/-- the rank-one identity in `SL₂` -/
theorem sl2_xy (b c : F) (hν : 1 + b * c ≠ 0) :
    uSL b * vSL c = vSL (c / (1 + b * c)) * HSL (Units.mk0 (1 + b * c) hν) * uSL (b / (1 + b * c)) := by
  have hν' : 1 + c * b ≠ 0 := by rwa [mul_comm]
  apply SL2_ext <;>
    simp [coe_uSL, coe_vSL, coe_HSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp <;> ring

end CFSG.LeanEval.Ore.TrialityD4Core
