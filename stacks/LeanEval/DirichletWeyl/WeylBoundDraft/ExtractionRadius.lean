module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

noncomputable def extractionRadius (Q α : ℝ) : ℝ := Q ^ (-α) / 16

theorem extractionRadius_pos {Q α : ℝ} (hQ : 1 ≤ Q) : 0 < extractionRadius Q α := by
  unfold extractionRadius
  exact div_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hQ) _) (by norm_num)

theorem extractionRadius_le {Q α : ℝ} (hQ : 1 ≤ Q) (hα : 0 ≤ α) :
    extractionRadius Q α ≤ 1 / 16 := by
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hQ (neg_nonpos.mpr hα)) (by norm_num)

theorem extractionRadius_inv {Q α : ℝ} (hQ : 0 < Q) :
    (extractionRadius Q α)⁻¹ = 16 * Q ^ α := by
  rw [extractionRadius, Real.rpow_neg hQ.le, inv_div, div_inv_eq_mul]

theorem extractionRadius_inv_cube {Q α : ℝ} (hQ : 0 < Q) :
    ((extractionRadius Q α)⁻¹) ^ 3 = 4096 * Q ^ (3 * α) := by
  rw [extractionRadius_inv hQ, mul_pow, ← Real.rpow_mul_natCast hQ.le]
  norm_num
  ring_nf

theorem radius_reflection_power_bound {Q α D : ℝ}
    (hQ : 1 ≤ Q) (hα : 0 < α) (hD : 0 ≤ D) :
    Q ^ (6 * D * extractionRadius Q α) ≤ Real.exp (3 * D / (8 * α)) := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hlog : Q ^ (-α) * Real.log Q ≤ 1 / α := by
    calc
      Q ^ (-α) * Real.log Q ≤ Q ^ (-α) * (Q ^ α / α) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hQpos.le hα)
          (Real.rpow_nonneg hQpos.le _)
      _ = 1 / α := by rw [← mul_div_assoc, ← Real.rpow_add hQpos]; simp
  rw [Real.rpow_def_of_pos hQpos]
  apply Real.exp_le_exp.mpr
  calc
    Real.log Q * (6 * D * extractionRadius Q α) =
        (6 * D / 16) * (Q ^ (-α) * Real.log Q) := by unfold extractionRadius; ring
    _ ≤ (6 * D / 16) * (1 / α) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 3 * D / (8 * α) := by ring

end DirichletWeylBound
