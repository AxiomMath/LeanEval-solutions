module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviTor
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Comm
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi
public import CFSG.ClassicalGroups.SpecialLinear.CyclicRootGroups

/-!
# ²E₆ route P, item 7 (`htor`): the pieces
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LeanEval.Ore.TwistedE6G Matrix
open scoped MatrixGroups

theorem conjD_coe {F : Type*} [Field F] (d : Fˣ) (M : SL(2, F)) :
    ((conjD d M : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      dMat (d : F) * (M : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F) := rfl

theorem conjD_uSL {F : Type*} [Field F] (d : Fˣ) (c : F) :
    conjD d (uSL c) = uSL ((d : F) * c) := by
  apply Subtype.ext
  have h : (d : F) * ((d⁻¹ : Fˣ) : F) = 1 := by rw [← Units.val_mul]; simp
  rw [conjD_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, coe_uSL, h]

theorem conjD_vSL {F : Type*} [Field F] (d : Fˣ) (c : F) :
    conjD d (vSL c) = vSL (((d⁻¹ : Fˣ) : F) * c) := by
  apply Subtype.ext
  have h : (d : F) * ((d⁻¹ : Fˣ) : F) = 1 := by rw [← Units.val_mul]; simp
  rw [conjD_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, coe_vSL, h, mul_comm]

theorem uSL_eq_transvection {F : Type*} [Field F] (c : F) :
    uSL c = SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) c := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_uSL, SpecialLinearGroup.transvection_coe, Matrix.single_apply]

theorem vSL_eq_transvection {F : Type*} [Field F] (c : F) :
    vSL c = SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) c := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_vSL, SpecialLinearGroup.transvection_coe, Matrix.single_apply]

/-- two homomorphisms from `SL₂(F)` agreeing on `uSL`, `vSL` agree -/
theorem sl2_hom_ext {F : Type*} [Field F] {G : Type*} [Group G] (f g : SL(2, F) →* G)
    (hu : ∀ c, f (uSL c) = g (uSL c)) (hv : ∀ c, f (vSL c) = g (vSL c)) : f = g := by
  have h : f.eqLocus g = ⊤ := by
    refine CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ ?_
    intro i j hij c
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · rw [← uSL_eq_transvection]; exact hu c
    · rw [← vSL_eq_transvection]; exact hv c
  ext M
  have : M ∈ f.eqLocus g := by rw [h]; trivial
  exact this

end CFSG.LeanEval.Ore.TwistedE6Core
