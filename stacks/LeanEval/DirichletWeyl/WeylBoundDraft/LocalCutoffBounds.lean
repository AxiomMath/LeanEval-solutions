module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffCalculus

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.LocalCutoffBounds
open Complex
open LocalCutoffCalculus
open scoped Topology ContDiff

/-- A single finite constant bounds the cutoff and its two coordinate derivatives everywhere. -/
theorem exists_bound {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |η z| ≤ M ∧ |fderiv ℝ η z 1| ≤ M ∧
      |fderiv ℝ η z I| ≤ M := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hη.continuous
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hη.continuous_fderiv (by simp))
  refine ⟨max 0 (max A B), le_max_left _ _, fun z => ⟨?_,?_,?_⟩⟩
  · exact (hA z).trans ((le_max_left A B).trans (le_max_right _ _))
  · simpa only [Real.norm_eq_abs, norm_one, mul_one] using
      ((fderiv ℝ η z).le_opNorm (1:ℂ)).trans
        (mul_le_mul_of_nonneg_right ((hB z).trans ((le_max_right A B).trans (le_max_right _ _))) (norm_nonneg (1:ℂ)))
  · simpa only [Real.norm_eq_abs, norm_I, mul_one] using
      ((fderiv ℝ η z).le_opNorm I).trans
        (mul_le_mul_of_nonneg_right ((hB z).trans ((le_max_right A B).trans (le_max_right _ _))) (norm_nonneg I))

/-- Squared cutoff value estimate for any real component map. -/
theorem value_sq_le {η : ℂ → ℝ} (ℓ : ℂ →L[ℝ] ℝ) (F : ℂ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) {z : ℂ} (hη : |η z| ≤ M) :
    ‖cut η ℓ F z‖^2 ≤ M^2 * ‖ℓ‖^2 * ‖F z‖^2 := by
  have h : ‖cut η ℓ F z‖ ≤ M * (‖ℓ‖ * ‖F z‖) := by
    simp only [cut, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hη (ℓ.le_opNorm (F z)) (abs_nonneg _) hM
  calc
    _ ≤ (M * (‖ℓ‖ * ‖F z‖))^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by ring

/-- Directional product bound retaining the original value and derivative terms. -/
theorem directional_sq_le {η : ℂ → ℝ} {F : ℂ → ℂ} (ℓ : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hη : DifferentiableAt ℝ η z) (hF : DifferentiableAt ℝ F z)
    {M : ℝ} (hM : 0 ≤ M) (hv : |η z| ≤ M) (v : ℂ)
    (hd : |fderiv ℝ η z v| ≤ M) :
    (fderiv ℝ (cut η ℓ F) z v)^2 ≤
      2 * (M^2 * ‖ℓ‖^2 * ‖F z‖^2 + M^2 * ‖ℓ‖^2 * ‖fderiv ℝ F z v‖^2) := by
  rw [fderiv_cut ℓ hη hF]
  have h₁ : |fderiv ℝ η z v * ℓ (F z)| ≤ M * (‖ℓ‖ * ‖F z‖) := by
    rw [abs_mul]
    exact mul_le_mul hd (ℓ.le_opNorm (F z)) (abs_nonneg _) hM
  have h₂ : |η z * ℓ (fderiv ℝ F z v)| ≤ M * (‖ℓ‖ * ‖fderiv ℝ F z v‖) := by
    rw [abs_mul]
    exact mul_le_mul hv (ℓ.le_opNorm _) (abs_nonneg _) hM
  have hs₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hs₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs₁ hs₂
  nlinarith [sq_nonneg (fderiv ℝ η z v * ℓ (F z) - η z * ℓ (fderiv ℝ F z v))]

/-- The genuine Riesz gradient is bounded by both original Euclidean derivative coordinates. -/
theorem gradient_sq_le {η : ℂ → ℝ} {F : ℂ → ℂ} (ℓ : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hη : DifferentiableAt ℝ η z) (hF : DifferentiableAt ℝ F z)
    {M : ℝ} (hM : 0 ≤ M) (hv : |η z| ≤ M)
    (hd₁ : |fderiv ℝ η z 1| ≤ M) (hdI : |fderiv ℝ η z I| ≤ M) :
    ‖RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.grad (cut η ℓ F) z‖^2 ≤
      8 * (M^2 * ‖ℓ‖^2) * (‖F z‖^2 + (‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2)) := by
  have h₁ := directional_sq_le ℓ hη hF hM hv 1 hd₁
  have h₂ := directional_sq_le ℓ hη hF hM hv I hdI
  have h₃ := gradient_sq_le_coordinates (cut η ℓ F) z
  change _ ≤ 8 * (M^2 * ‖ℓ‖^2) * (‖F z‖^2 + (‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2))
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖ℓ‖),
    mul_nonneg (mul_nonneg (sq_nonneg M) (sq_nonneg ‖ℓ‖))
      (add_nonneg (sq_nonneg ‖fderiv ℝ F z 1‖) (sq_nonneg ‖fderiv ℝ F z I‖))]

end DirichletWeylBound.LocalCutoffBounds
