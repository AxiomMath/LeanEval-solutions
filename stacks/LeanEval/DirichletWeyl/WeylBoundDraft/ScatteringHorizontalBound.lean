module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringHorizontalKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScatteringHorizontalBound
open Complex Real MeasureTheory Set

/-- The real distance weight for the actual horizontal scattering contour. -/
def weight (σ : ℝ) : ℝ := 1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))

lemma weight_nonneg {σ : ℝ} (hσ : 1 / 2 ≤ σ) : 0 ≤ weight σ := by
  unfold weight
  positivity

lemma integrable_weight : IntegrableOn weight (Ioo (1 / 2) (5 / 4)) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 3 / 4)
    (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).comp_sub_right (1 / 2)
  norm_num only [zero_add, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num] at h
  exact (integrableOn_const (measure_Ioo_lt_top.ne)).add (h.1.mono_set Ioo_subset_Ioc_self)

lemma exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → ∀ σ t : ℝ,
    1 / 2 < σ → σ ≤ 5 / 4 → 1 ≤ |t| →
    ‖EisensteinContinuation.scatteringFactor χ ((σ : ℂ) + I * t) *
      riemannZeta (2 * ((σ : ℂ) + I * t) - 1)‖ ≤ C * weight σ * (1 + |t|) ^ 3 := by
  obtain ⟨C, hC, hc⟩ := ScatteringHorizontalKernel.exists_base_strip_bound
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ σ t hσ hσ1 ht
  exact (ScatteringHorizontalKernel.norm_quadratic_le_base χ hχ (by simpa using hσ)).trans
    (hc σ t hσ hσ1 ht)

lemma continuousOn_horizontal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : t ≠ 0) : ContinuousOn (fun σ : ℝ =>
      EisensteinContinuation.scatteringFactor χ ((σ : ℂ) + I * t) *
        riemannZeta (2 * ((σ : ℂ) + I * t) - 1)) (Ioo (1 / 2) (5 / 4)) := by
  intro σ hσ
  apply ContinuousAt.continuousWithinAt
  have hline : ContinuousAt (fun σ : ℝ => (σ : ℂ) + I * t) σ := by fun_prop
  have hs : 1 / 2 < (((σ : ℂ) + I * t)).re := by simpa using hσ.1
  apply ((EisensteinContinuation.differentiableAt_scatteringFactor χ hs).continuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + I * t) hline).mul
  apply (differentiableAt_riemannZeta ?_).continuousAt.comp (f := fun σ : ℝ => 2 * ((σ : ℂ) + I * t) - 1) (by fun_prop)
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact ht (by linarith)

/-- Genuine integrability of the actual horizontal scattering segment, up to the
critical endpoint. The sole excluded height is harmless for contour limits. -/
lemma integrable_horizontal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {t : ℝ} (ht : 1 ≤ |t|) : IntegrableOn (fun σ : ℝ =>
      EisensteinContinuation.scatteringFactor χ ((σ : ℂ) + I * t) *
        riemannZeta (2 * ((σ : ℂ) + I * t) - 1)) (Ioo (1 / 2) (5 / 4)) := by
  obtain ⟨C, hC, hc⟩ := exists_bound
  have ht0 : t ≠ 0 := by intro h; norm_num [h] at ht
  apply ((integrable_weight.const_mul C).mul_const ((1 + |t|) ^ 3)).mono'
    ((continuousOn_horizontal χ ht0).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  exact hc q χ hχ σ t hσ.1 hσ.2.le ht

/-- An absolute polynomial bound on the integrated actual horizontal edge. -/
lemma exists_integrated_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → ∀ t : ℝ, 1 ≤ |t| →
      (∫ σ in Ioo (1 / 2 : ℝ) (5 / 4),
        ‖EisensteinContinuation.scatteringFactor χ ((σ : ℂ) + I * t) *
          riemannZeta (2 * ((σ : ℂ) + I * t) - 1)‖) ≤ A * (1 + |t|) ^ 3 := by
  obtain ⟨C, hC, hc⟩ := exists_bound
  have hw : 0 ≤ ∫ σ in Ioo (1 / 2 : ℝ) (5 / 4), weight σ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    exact weight_nonneg hσ.1.le
  refine ⟨C * (∫ σ in Ioo (1 / 2 : ℝ) (5 / 4), weight σ), mul_nonneg hC hw, ?_⟩
  intro q _ χ hχ t ht
  calc
    _ ≤ ∫ σ in Ioo (1 / 2 : ℝ) (5 / 4), C * weight σ * (1 + |t|) ^ 3 := by
      apply integral_mono_ae (integrable_horizontal χ hχ ht).norm
        ((integrable_weight.const_mul C).mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      exact hc q χ hχ σ t hσ.1 hσ.2.le ht
    _ = _ := by rw [integral_mul_const, integral_const_mul]

end DirichletWeylBound.ScatteringHorizontalBound
