module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.Basic

/-!
# Node `lf-A1-decomp`: `SL₂ = U L U L`, hence `PSL₂ = U L U L`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.A1

open CFSG.LocalAnalysis.ComponentInitial

variable {K : Type} [Field K]

theorem sl2_ULU (G : Matrix.SpecialLinearGroup (Fin 2) K) (hr : (G : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    G = sl2Upper K ((G 0 0 - 1) / G 1 0) * sl2Lower K (G 1 0) * sl2Upper K ((G 1 1 - 1) / G 1 0) := by
  have hdet := G.det_coe
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    first | ring1 | linear_combination (-1 : K) * hdet

theorem sl2_ULUL (G : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ a b c d : K, G = sl2Upper K a * sl2Lower K b * sl2Upper K c * sl2Lower K d := by
  by_cases hr : (G : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · set G' := G * sl2Lower K 1 with hG'
    have hr' : (G' : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      have hdet := G.det_coe
      rw [Matrix.det_fin_two, hr] at hdet
      simp [hG', Matrix.mul_apply, Fin.sum_univ_two, hr]
      intro h
      rw [h] at hdet; simp at hdet
    have := sl2_ULU G' hr'
    refine ⟨((G' : Matrix (Fin 2) (Fin 2) K) 0 0 - 1) / (G' : Matrix (Fin 2) (Fin 2) K) 1 0,
      (G' : Matrix (Fin 2) (Fin 2) K) 1 0,
      ((G' : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) / (G' : Matrix (Fin 2) (Fin 2) K) 1 0, -1, ?_⟩
    have e : G = G' * sl2Lower K (-1) := by
      rw [hG', mul_assoc, ← sl2Lower_add]; simp [sl2Lower_zero]
    rw [e]
    conv_lhs => rw [this]
  · refine ⟨((G : Matrix (Fin 2) (Fin 2) K) 0 0 - 1) / (G : Matrix (Fin 2) (Fin 2) K) 1 0,
      (G : Matrix (Fin 2) (Fin 2) K) 1 0,
      ((G : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) / (G : Matrix (Fin 2) (Fin 2) K) 1 0, 0, ?_⟩
    rw [sl2Lower_zero, mul_one]
    exact sl2_ULU G hr

end NikolovSegal.Quasisimple.LargeField.A1
