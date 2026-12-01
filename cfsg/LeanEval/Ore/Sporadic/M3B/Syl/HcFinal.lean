module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls
public import LeanEval.Ore.Sporadic.M3B.StepTM
public import LeanEval.Ore.Sporadic.M3B.FixData

/-!
# M-3B P9 (Sylow-2 data): the class data `hcls` and `hcls8` of the involutions of `R = ρ(H0)`
-/

public section

set_option maxRecDepth 400000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix Module UPure CFSG.AGLEmbedding.Norton.MON5_7

theorem finrank_ker_add_rank (M : Matrix (Fin 12) (Fin 12) (ZMod 3)) :
    finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' M)) + M.rank = 12 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have h1 : finrank (ZMod 3) (LinearMap.range (Matrix.mulVecLin M)) = M.rank := rfl
  have h2 : finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' M)) =
      finrank (ZMod 3) (LinearMap.ker (Matrix.mulVecLin M)) := rfl
  simp only [finrank_fin_fun] at h
  omega

theorem finrank_ker_conj (B : Matrix (Fin 12) (Fin 12) (ZMod 3)) (h : GL (Fin 12) (ZMod 3)) :
    finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' ((h : Matrix (Fin 12) (Fin 12) (ZMod 3)) * B *
      ((h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))))) =
    finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' B)) := by
  have hr : ((h : Matrix (Fin 12) (Fin 12) (ZMod 3)) * B *
      ((h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))).rank = B.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by
      have := (Matrix.GeneralLinearGroup.det h⁻¹).isUnit
      simpa [Matrix.GeneralLinearGroup.det] using this),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by
      have := (Matrix.GeneralLinearGroup.det h).isUnit
      simpa [Matrix.GeneralLinearGroup.det] using this)]
  have h1 := finrank_ker_add_rank ((h : Matrix (Fin 12) (Fin 12) (ZMod 3)) * B *
      ((h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
  have h2 := finrank_ker_add_rank B
  omega

theorem mfix_eq_finrank_ker' (A : GL (Fin 12) (ZMod 3)) :
    mfix A = finrank (ZMod 3) (LinearMap.ker (Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1))) := by
  unfold mfix fixS
  have : (Matrix.GeneralLinearGroup.toLin A : (Fin 12 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3)) - 1 =
      Matrix.toLin' ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) := by
    rw [map_sub, Matrix.toLin'_one]; rfl
  rw [this]

theorem mfix_conj (A h : GL (Fin 12) (ZMod 3)) : mfix (h * A * h⁻¹) = mfix A := by
  rw [mfix_eq_finrank_ker', mfix_eq_finrank_ker']
  have : ((h * A * h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1 =
      (h : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((A : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) *
        ((h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
    have hh : (h : Matrix (Fin 12) (Fin 12) (ZMod 3)) * ((h⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hh]
  rw [this, finrank_ker_conj]

end CFSG.LeanEval.Ore.M3B
