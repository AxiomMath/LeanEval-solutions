module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaBetaRatio
open Complex Real MeasureTheory Set

lemma norm_beta_le_real {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (t : ℝ) :
    ‖Complex.betaIntegral ((a : ℂ) + I * t) δ‖ ≤
      (Complex.betaIntegral (a : ℂ) δ).re := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ ((a : ℂ) + I * t - 1) *
    (1 - (x : ℂ)) ^ ((δ : ℂ) - 1)
  let g : ℝ → ℂ := fun x => (x : ℂ) ^ ((a : ℂ) - 1) *
    (1 - (x : ℂ)) ^ ((δ : ℂ) - 1)
  have hg : IntegrableOn g (Ioo 0 1) :=
    ((Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hδ)).1).mono_set Ioo_subset_Ioc_self
  have he : ∀ x ∈ Ioo (0 : ℝ) 1, ‖f x‖ = (g x).re := by
    intro x hx
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have hr : g x = ((x ^ (a - 1) * (1 - x) ^ (δ - 1) : ℝ) : ℂ) := by
      dsimp [g]
      rw [ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow h1.le]
      push_cast
      rfl
    rw [hr]
    dsimp only [f]
    rw [norm_mul, show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos h1]
    simp
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  change ‖∫ x in Ioo 0 1, f x‖ ≤ _
  calc
    _ ≤ ∫ x in Ioo 0 1, ‖f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in Ioo 0 1, (g x).re := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact he x hx
    _ = (∫ x in Ioo 0 1, g x).re := integral_re hg
    _ = _ := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

/-- Beta's integral bounds a decreasing horizontal Gamma ratio, uniformly when
its nonnegative real displacement tends to zero. -/
lemma norm_ratio_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (t : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + I * t) / Complex.Gamma ((a + δ : ℝ) + I * t)‖ ≤
      Real.Gamma a / Real.Gamma (a + δ) := by
  rcases eq_or_lt_of_le hδ with hδ0 | hδpos
  · subst δ
    have hz : Complex.Gamma ((a : ℂ) + I * t) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
    simp [hz, (Real.Gamma_pos_of_pos ha).ne']
  have hb := norm_beta_le_real ha hδpos t
  have haδ : 0 < a + δ := add_pos ha hδpos
  rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) δ (by simpa using ha) (by simpa using hδpos)] at hb
  have hreal : (Complex.Gamma (a : ℂ) * Complex.Gamma (δ : ℂ) /
      Complex.Gamma ((a : ℂ) + δ)).re =
      Real.Gamma a * Real.Gamma δ / Real.Gamma (a + δ) := by
    rw [← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← ofReal_mul, ← ofReal_div, ofReal_re]
  rw [hreal, Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + I * t) δ
    (by simpa using ha) (by simpa using hδpos), norm_div, norm_mul,
    Complex.Gamma_ofReal, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hδpos)] at hb
  have he : (a : ℂ) + I * t + δ = ((a + δ : ℝ) : ℂ) + I * t := by push_cast; ring
  rw [he] at hb
  rw [norm_div]
  apply (mul_le_mul_iff_left₀ (Real.Gamma_pos_of_pos hδpos)).mp
  exact (le_of_eq (by ring)).trans (hb.trans (le_of_eq (by ring)))

lemma exists_compact_ratio_bound : ∃ K : ℝ, 1 ≤ K ∧
    ∀ a b t : ℝ, a ∈ Icc (1 / 4 : ℝ) 2 → b ∈ Icc (1 / 4 : ℝ) 2 → a ≤ b →
      ‖Complex.Gamma ((a : ℂ) + I * t) / Complex.Gamma ((b : ℂ) + I * t)‖ ≤ K := by
  have hg : ContinuousOn Real.Gamma (Ioi 0) := by
    intro x hx
    apply (Real.differentiableAt_Gamma ?_).continuousAt.continuousWithinAt
    intro n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change 0 < x at hx
    linarith
  have hc : ContinuousOn (fun p : ℝ × ℝ => Real.Gamma p.1 / Real.Gamma p.2)
      (Icc (1 / 4 : ℝ) 2 ×ˢ Icc (1 / 4 : ℝ) 2) := by
    apply (hg.comp continuous_fst.continuousOn (fun p hp => by
      change 0 < p.1; linarith [hp.1.1])).div
      (hg.comp continuous_snd.continuousOn (fun p hp => by
        change 0 < p.2; linarith [hp.2.1]))
    intro p hp
    exact (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro a b t ha hb hab
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have h := norm_ratio_le ha0 (sub_nonneg.mpr hab) t
  rw [add_sub_cancel] at h
  apply h.trans
  have hk := (hK (a, b) ⟨ha, hb⟩).trans (le_max_right 1 K)
  simpa only [Real.norm_eq_abs, abs_of_pos (div_pos
    (Real.Gamma_pos_of_pos ha0) (Real.Gamma_pos_of_pos hb0))] using hk

end DirichletWeylBound.GammaBetaRatio
