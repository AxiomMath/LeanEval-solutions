module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEulerClassification
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.EulerModelMass

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EulerLargeUniqueness
open Set MeasureTheory WeakEulerClassification EulerModelMass
open scoped Topology

theorem positive_mass_lower (A : ℂ) {a : ℝ} (ha : 0 < a) :
    a^7*‖A‖^2 ≤ ∫ y in Icc a (2*a), ‖model A 0 y‖^2 := by
  have hi := integrable_band A (0:ℂ) (b := 2*a) ha
  have h := setIntegral_mono_on (integrable_const (a^6*‖A‖^2)) hi measurableSet_Icc (fun y hy => by
    have hyp : 0 < y := lt_of_lt_of_le ha hy.1
    have he : ‖model A 0 y‖^2 = y^6*‖A‖^2 := by
      simp only [model, smul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hyp.le 3)]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hy.1 6) (sq_nonneg _))
  rw [integral_const_band _ ha] at h
  linarith

/-- The coarse a^6 dyadic squared-mass bound already excludes the remaining y^3 solution. -/
theorem positive_coefficient_zero (A : ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a : ℝ, 1 ≤ a →
      (∫⁻ y in Icc a (2*a), ENNReal.ofReal (‖model A 0 y‖^2)) ≤ ENNReal.ofReal (K*a^6)) :
    A = 0 := by
  have he (a : ℝ) (ha1 : 1 ≤ a) : ‖A‖^2 ≤ K/a := by
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hi := integral_bound A (0:ℂ) ha (mul_nonneg hK (pow_nonneg ha.le 6)) (hb a ha1)
    have h := (positive_mass_lower A ha).trans hi
    have h' : a^6 * (a*‖A‖^2) ≤ a^6*K := by linarith
    have h'' := (mul_le_mul_iff_right₀ (pow_pos ha 6)).mp h'
    exact (le_div_iff₀ ha).mpr (by nlinarith)
  have ht : Filter.Tendsto (fun a : ℝ => K/a) Filter.atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul K
  have hle : ‖A‖^2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    ((Filter.eventually_ge_atTop (1:ℝ)).mono fun a ha => he a ha)
  have hn : ‖A‖ = 0 := by nlinarith [norm_nonneg A]
  exact norm_eq_zero.mp hn

end DirichletWeylBound.EulerLargeUniqueness
