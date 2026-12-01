module

public import LeanEval.Ore.Sporadic.B3B.Model
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# 9-layer: the form `Om`, symplectic invariance on `S`, and the shape of `kappa`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the alternating form `v ↦ vᵀ frm w` -/
@[expose] def Om (v w : V) : ZMod 3 := v ⬝ᵥ (frm *ᵥ w)

theorem three_eq : (3 : ZMod 3) = 0 := by decide

theorem Om_add_left (a b w : V) : Om (a + b) w = Om a w + Om b w := by
  simp [Om, add_dotProduct]
theorem Om_add_right (v a b : V) : Om v (a + b) = Om v a + Om v b := by
  simp [Om, Matrix.mulVec_add, dotProduct_add]
theorem Om_sub_left (a b w : V) : Om (a - b) w = Om a w - Om b w := by
  simp [Om, sub_dotProduct]
theorem Om_sub_right (v a b : V) : Om v (a - b) = Om v a - Om v b := by
  simp [Om, Matrix.mulVec_sub, dotProduct_sub]
theorem Om_neg_left (a w : V) : Om (-a) w = - Om a w := by
  simp [Om, neg_dotProduct]
theorem Om_neg_right (v a : V) : Om v (-a) = - Om v a := by
  simp [Om, Matrix.mulVec_neg, dotProduct_neg]
theorem Om_zero_left (w : V) : Om 0 w = 0 := by simp [Om]
theorem Om_zero_right (v : V) : Om v 0 = 0 := by simp [Om]

theorem Om_self (v : V) : Om v v = 0 := by
  simp only [Om, frm, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (v 0 * v 4 + v 1 * v 5 + v 2 * v 6 + v 3 * v 7) * three_eq

theorem Om_comm (v w : V) : Om v w = - Om w v := by
  simp only [Om, frm, dotProduct, Matrix.mulVec, Fin.sum_univ_eight]
  simp [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (v 0 * w 4 + v 1 * w 5 + v 2 * w 6 + v 3 * w 7 + v 4 * w 0 + v 5 * w 1 + v 6 * w 2 + v 7 * w 3) * three_eq

theorem Om_mulVec (M : Mat8) (h : Mᵀ * frm * M = frm) (v w : V) :
    Om (M *ᵥ v) (M *ᵥ w) = Om v w := by
  have e1 : M *ᵥ v = v ᵥ* Mᵀ := (Matrix.vecMul_transpose _ _).symm
  unfold Om
  rw [e1, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, h]
  rw [Matrix.dotProduct_mulVec]

theorem symp_gS0 : ((gS0 : GL (Fin 8) (ZMod 3)) : Mat8)ᵀ * frm * ((gS0 : GL (Fin 8) (ZMod 3)) : Mat8) = frm := by
  decide +kernel
theorem symp_gS1 : ((gS1 : GL (Fin 8) (ZMod 3)) : Mat8)ᵀ * frm * ((gS1 : GL (Fin 8) (ZMod 3)) : Mat8) = frm := by
  decide +kernel

theorem symp_of_mem {g : GL (Fin 8) (ZMod 3)} (hg : g ∈ S) :
    ((g : GL (Fin 8) (ZMod 3)) : Mat8)ᵀ * frm * (g : Mat8) = frm := by
  unfold S at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact symp_gS0
    · exact symp_gS1
  | one => simp
  | mul x y _ _ hx hy =>
    simp only [Units.val_mul, Matrix.transpose_mul]
    calc (↑y)ᵀ * (↑x)ᵀ * frm * (↑x * ↑y) = (↑y)ᵀ * ((↑x)ᵀ * frm * ↑x) * ↑y := by
          simp only [Matrix.mul_assoc]
      _ = frm := by rw [hx, hy]
  | inv x _ hx =>
    have h1 : (x : Mat8) * (↑x⁻¹ : Mat8) = 1 := by simp
    calc ((↑x⁻¹ : Mat8))ᵀ * frm * (↑x⁻¹ : Mat8)
        = ((↑x⁻¹ : Mat8))ᵀ * ((x : Mat8)ᵀ * frm * x) * (↑x⁻¹ : Mat8) := by rw [hx]
      _ = ((x : Mat8) * (↑x⁻¹ : Mat8))ᵀ * frm * ((x : Mat8) * (↑x⁻¹ : Mat8)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = frm := by rw [h1]; simp

theorem Om_act (A : S) (v w : V) : Om (act A v) (act A w) = Om v w :=
  Om_mulVec _ (symp_of_mem A.2) v w

end CFSG.LeanEval.Ore.B3B
