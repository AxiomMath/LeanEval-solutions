module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityBounds
open Complex MeasureTheory Set

/-- The positive Gamma integral bounds the norm throughout the right half-plane. -/
lemma norm_le_real {z : ℂ} (hz : 0<z.re) : ‖Gamma z‖≤Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Complex.GammaIntegral,Real.Gamma_eq_integral hz]
  apply norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]
  exact le_rfl

lemma parameter_re (e v : ℝ) : ((e:ℂ)+I*v).re=e := by simp

lemma norm_parameter_sq (e v : ℝ) : ‖(e:ℂ)+I*v‖^2=e^2+v^2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

lemma gamma_continuous {e : ℝ} (he : 0<e) :
    Continuous (fun v : ℝ => Gamma ((e:ℂ)+I*v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (Complex.continuousAt_Gamma _ ?_).comp
    (by fun_prop : ContinuousAt (fun v : ℝ => (e:ℂ)+I*v) v)
  intro n hn
  have hh := congrArg Complex.re hn
  simp at hh
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- One genuine Gamma shift supplies an integrable inverse-quadratic bound. -/
lemma weighted_norm_sq {e : ℝ} (he : 0<e) (v : ℝ) :
    (e^2+v^2)*‖Gamma ((e:ℂ)+I*v)‖^2≤Real.Gamma (e+1)^2 := by
  have hz : (e:ℂ)+I*v≠0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hg := norm_le_real (z := (e:ℂ)+I*v+1) (by simpa using (by linarith : 0<e+1))
  rw [Complex.Gamma_add_one _ hz,norm_mul] at hg
  simp at hg
  have hp := Real.Gamma_pos_of_pos (by linarith : 0<e+1)
  have hh := mul_self_le_mul_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hg
  rw [←norm_parameter_sq e v]
  nlinarith

lemma norm_sq_le {e : ℝ} (he : 0<e) (v : ℝ) :
    ‖Gamma ((e:ℂ)+I*v)‖^2≤Real.Gamma (e+1)^2/(e^2+v^2) := by
  apply (le_div_iff₀ (by positivity : 0<e^2+v^2)).mpr
  simpa only [mul_comm] using weighted_norm_sq he v

lemma integrable_inverse_quadratic {e : ℝ} (he : 0<e) :
    Integrable (fun v : ℝ => (e^2+v^2)⁻¹) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero he.ne')).const_mul (e^2)⁻¹
  convert h using 1
  funext v
  field_simp

lemma integrable_norm_sq {e : ℝ} (he : 0<e) :
    Integrable (fun v : ℝ => ‖Gamma ((e:ℂ)+I*v)‖^2) := by
  apply ((integrable_inverse_quadratic he).const_mul (Real.Gamma (e+1)^2)).mono'
  · exact ((gamma_continuous he).norm.pow 2).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [div_eq_mul_inv] using norm_sq_le he v

/-- The shifted real Gamma values have one bound valid down to e=0. -/
lemma exists_uniform_shift_bound : ∃ C : ℝ, 0<C ∧
    ∀e:ℝ,0<e→e≤1→Real.Gamma (e+1)≤C := by
  have hc : ContinuousOn Real.Gamma (Icc 1 2) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0<x; linarith [hx.1])
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro e he he1
  exact (le_abs_self _).trans ((hC (e+1) ⟨by linarith,by linarith⟩).trans (le_max_right _ _))

end DirichletWeylBound.GammaProbabilityBounds
