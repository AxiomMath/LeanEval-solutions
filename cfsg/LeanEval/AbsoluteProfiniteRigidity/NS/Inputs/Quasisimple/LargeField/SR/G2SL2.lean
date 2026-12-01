module

public import CFSG.LieType.Chevalley.RankOneGaussian

/-!
# Node `lf-SR-G2-sl2`: `SL₂(K) = U V U V U` (`U` upper, `V` lower unitriangular)
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.LieType.Chevalley Matrix

variable {K : Type} [Field K]

theorem sr_uSL_zero : (uSL (0 : K)) = 1 := SL2_ext (by simp [coe_uSL]) (by simp [coe_uSL])
  (by simp [coe_uSL]) (by simp [coe_uSL])

theorem sr_vSL_zero : (vSL (0 : K)) = 1 := SL2_ext (by simp [coe_vSL]) (by simp [coe_vSL])
  (by simp [coe_vSL]) (by simp [coe_vSL])

theorem sr_vSL_add (s t : K) : vSL (s + t) = vSL s * vSL t := by
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem sr_vSL_eq_conj (c : K) : vSL c = WSL * uSL (-c) * WSL⁻¹ := by
  refine eq_mul_inv_of_mul_eq ?_
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_WSL, coe_uSL, coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem sr_uvu {g : SL2 K} (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    ∃ x c y : K, g = uSL x * vSL c * uSL y := by
  have hdet := det_SL2 g
  refine ⟨((g : Matrix (Fin 2) (Fin 2) K) 0 0 - 1) / (g : Matrix (Fin 2) (Fin 2) K) 1 0,
    (g : Matrix (Fin 2) (Fin 2) K) 1 0,
    ((g : Matrix (Fin 2) (Fin 2) K) 1 1 - 1) / (g : Matrix (Fin 2) (Fin 2) K) 1 0, ?_⟩
  refine SL2_ext ?_ ?_ ?_ ?_ <;>
    simp [coe_uSL, coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  · ring
  · linear_combination -hdet
  · ring

theorem sr_five (g : SL2 K) :
    ∃ x₁ c₂ x₃ c₄ x₅ : K, g = uSL x₁ * vSL c₂ * uSL x₃ * vSL c₄ * uSL x₅ := by
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have ha := SL2_apply_zero_zero_ne_zero hc
    have h1 : ((vSL (1 : K) * g : SL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
      simpa [coe_vSL, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    obtain ⟨x, c, y, h⟩ := sr_uvu h1
    refine ⟨0, -1, x, c, y, ?_⟩
    rw [sr_uSL_zero, one_mul]
    have : g = vSL (-1) * (vSL 1 * g) := by
      rw [← mul_assoc, ← sr_vSL_add]; simp [sr_vSL_zero]
    calc g = vSL (-1) * (vSL 1 * g) := this
      _ = _ := by rw [h]; simp only [mul_assoc]
  · obtain ⟨x, c, y, h⟩ := sr_uvu hc
    exact ⟨x, c, y, 0, 0, by rw [h, sr_vSL_zero, sr_uSL_zero]; simp⟩

end NikolovSegal.Quasisimple.LargeField.SR
