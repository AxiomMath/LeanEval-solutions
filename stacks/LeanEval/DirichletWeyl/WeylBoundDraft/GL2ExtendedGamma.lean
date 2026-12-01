module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2InteriorWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2WideRecurrence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GL2ExtendedGamma
open Complex Set GL2InteriorWeight GL2WideGamma

/-- A wide-strip ratio bound through the positive shifted argument, including reciprocal zeros. -/
theorem GammaReal_ratio_le {a : ℝ} (ha : -(1 : ℝ) ≤ a) (ha' : a ≤ 3) (t v : ℝ) :
    ‖Gammaℝ (((a+2 : ℝ) : ℂ)+I*((t+v : ℝ) : ℂ)) * (Gammaℝ ((a : ℂ)+I*t))⁻¹‖ ≤
      3 * (1+|t|) * Real.exp (6*|v|) := by
  let s : ℂ := (a : ℂ)+I*t
  have hpos : 0 < (s+2).re := by dsimp [s]; norm_num; linarith
  have hg : 0 < ‖Gammaℝ (s+2)‖ := norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hpos)
  have hshift := GammaFactorShift.GammaReal_vertical_shift (x := a+2) (by linarith) t v
  have he : (((a+2 : ℝ) : ℂ)+I*t) = s+2 := by dsimp [s]; push_cast; ring
  rw [he] at hshift
  have hsbound : ‖s‖ ≤ 3*(1+|t|) := by
    have habs : |a| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ ‖(a:ℂ)‖ + ‖I*(t:ℂ)‖ := norm_add_le _ _
      _ = |a|+|t| := by simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by nlinarith [abs_nonneg t]
  have hcoef : ‖s/2/(Real.pi:ℂ)‖ ≤ 3*(1+|t|) := by
    rw [norm_div,norm_div]
    norm_num only [norm_ofNat, Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      ((div_le_self (norm_nonneg s) (by norm_num : (1:ℝ) ≤ 2)).trans hsbound)
  change ‖_ * (Gammaℝ s)⁻¹‖ ≤ _
  rw [inverse_GammaReal_add_two, norm_mul, norm_mul, norm_inv]
  calc
    _ ≤ (Real.exp (6*|v|)*‖Gammaℝ (s+2)‖) * ((3*(1+|t|))*‖Gammaℝ (s+2)‖⁻¹) :=
      mul_le_mul hshift (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp

/-- The actual character Gamma factor obeys the same uniform bound across the wider strip. -/
theorem gammaFactor_ratio_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : -(1 : ℝ) ≤ x) (hx' : x ≤ 2) (t v : ℝ) :
    ‖χ.gammaFactor (((x+2 : ℝ) : ℂ)+I*((t+v : ℝ) : ℂ)) *
      GL2ComplexWeight.reciprocalGammaFactor χ ((x : ℂ)+I*t)‖ ≤
      3*(1+|t|)*Real.exp (6*|v|) := by
  rw [GL2ComplexWeight.reciprocalGammaFactor,gammaFactor_base,gammaFactor_base]
  have he : parityPoint χ (x+2) = parityPoint χ x+2 := by unfold parityPoint; ring
  rw [he]
  exact GammaReal_ratio_le (by linarith [(parityPoint_bounds χ x).1])
    (by linarith [(parityPoint_bounds χ x).2]) t v

end DirichletWeylBound.GL2ExtendedGamma
