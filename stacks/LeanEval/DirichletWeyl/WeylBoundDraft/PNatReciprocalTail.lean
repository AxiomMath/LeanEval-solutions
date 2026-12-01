module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePowerLattice

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PNatReciprocalTail
open PositivePowerLattice

lemma pointwise {R : ℝ} (hR : 0<R) (r : ℕ+) (hr : R<(r:ℝ)) :
    1/(r:ℝ)^2≤R^(-(1/2:ℝ))*coordinate (3/2) r := by
  have hn : (0:ℝ)<r := by positivity
  have he : (1/(r:ℝ)^2)=coordinate (3/2) r*(r:ℝ)^(-(1/2:ℝ)) := by
    unfold coordinate
    rw [←Real.rpow_add hn]
    norm_num
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hR hr.le (by norm_num)) (coordinate_pos _ _).le

@[expose] def tail (R : ℝ) (f : ℕ+→ℂ) (r : ℕ+) : ℂ := if R<(r:ℝ) then f r else 0

/-- A reciprocal-square majorant gives a uniform absolutely convergent modulus tail. -/
theorem bound {K R : ℝ} (hK : 0≤K) (hR : 0<R) (f : ℕ+→ℂ)
    (hf : ∀r,‖f r‖≤K/(r:ℝ)^2) :
    Summable (fun r => ‖tail R f r‖) ∧
    (∑'r:ℕ+,‖tail R f r‖)≤K*R^(-(1/2:ℝ))*(∑'r:ℕ+,coordinate (3/2) r) := by
  have hm := (summable_coordinate (by norm_num : (1:ℝ)<3/2)).mul_left (K*R^(-(1/2:ℝ)))
  have hb (r:ℕ+) : ‖tail R f r‖≤K*R^(-(1/2:ℝ))*coordinate (3/2) r := by
    unfold tail
    split_ifs with hr
    · apply (hf r).trans
      have h := mul_le_mul_of_nonneg_left (pointwise hR r hr) hK
      simpa only [mul_one_div,mul_assoc] using h
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hR.le _)) (coordinate_pos _ _).le
  have hs := hm.of_nonneg_of_le (fun r => norm_nonneg _) hb
  refine ⟨hs,(hs.tsum_le_tsum hb hm).trans_eq ?_⟩
  exact (summable_coordinate (by norm_num : (1:ℝ)<3/2)).tsum_mul_left _

/-- The same bound controls the actual difference from the finite-modulus restriction. -/
theorem difference {K R : ℝ} (hK : 0≤K) (hR : 0<R) (f : ℕ+→ℂ)
    (hf : ∀r,‖f r‖≤K/(r:ℝ)^2) :
    ‖(∑'r:ℕ+,f r)-(∑'r:ℕ+,if (r:ℝ)≤R then f r else 0)‖≤
      K*R^(-(1/2:ℝ))*(∑'r:ℕ+,coordinate (3/2) r) := by
  have hm := (summable_coordinate (by norm_num : (1:ℝ)<2)).mul_left K
  have hbs (r:ℕ+) : ‖f r‖≤K*coordinate 2 r := by simpa [coordinate,div_eq_mul_inv] using hf r
  have hs := (hm.of_nonneg_of_le (fun r => norm_nonneg _) hbs).of_norm
  have hi := hs.indicator {r:ℕ+ | (r:ℝ)≤R}
  have ht := bound hK hR f hf
  change ‖(∑'r:ℕ+,f r)-(∑'r:ℕ+,({r:ℕ+ | (r:ℝ)≤R}.indicator f) r)‖≤_
  rw [←hs.tsum_sub hi]
  have he (r:ℕ+) : f r-({r:ℕ+ | (r:ℝ)≤R}.indicator f) r=tail R f r := by
    by_cases hr : (r:ℝ)≤R
    · simp [tail,hr,not_lt.mpr hr]
    · simp [tail,hr,lt_of_not_ge hr]
  simp only [he]
  exact (norm_tsum_le_tsum_norm ht.1).trans ht.2

end DirichletWeylBound.PNatReciprocalTail
