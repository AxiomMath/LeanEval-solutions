module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Whittaker
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerMellin

set_option maxSynthPendingDepth 3

/-!
# Positivity of `Wh` at large `v` (S4c)

`W_{1/4,μ}(t) = t^{1/4} e^{-t/2} (1 + o(1))` from the Laplace-type integral representation: the substitution `r = ts`
and dominated convergence give `Γ(a) t^{-a}(1 + o(1))` for the integral.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology Complex

/-- The rescaled integral `∫₀^∞ e^{-r} r^{a-1} (1 + r/t)^{b} dr` with `a = μ + 1/4`, `b = μ - 1/4`. -/
def wJ (μ : ℂ) (t : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1) * (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 1 / 4)

lemma wJ_scaling (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - 1 / 4 - 1 / 2) * (1 + (s : ℂ)) ^ (μ + 1 / 4 - 1 / 2) =
      (t : ℂ) ^ (-(μ + 1 / 4)) * wJ μ t := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h := integral_comp_mul_left_Ioi
    (fun r : ℝ => Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4 - 1 / 2) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ + 1 / 4 - 1 / 2)) 0 ht
  have e1 : ∀ x : ℝ, (fun r : ℝ => Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4 - 1 / 2) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ + 1 / 4 - 1 / 2)) (t * x) =
      Complex.exp (-(t : ℂ) * x) * (x : ℂ) ^ (μ - 1 / 4 - 1 / 2) * (1 + (x : ℂ)) ^ (μ + 1 / 4 - 1 / 2) := by
    intro x
    simp only
    rw [show t * x / t = x by field_simp]
    push_cast; ring_nf
  simp only [e1] at h
  rw [h, mul_zero]
  have e2 : ∀ r ∈ Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (((r / t : ℝ)) : ℂ) ^ (μ - 1 / 4 - 1 / 2) *
      (1 + ((r / t : ℝ) : ℂ)) ^ (μ + 1 / 4 - 1 / 2) =
      ((t : ℂ) ^ (μ - 1 / 4 - 1 / 2))⁻¹ * (Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1) *
        (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 1 / 4)) := by
    intro r hr
    have hr : 0 < r := hr
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hr.le ht.le]
    rw [show μ + 1 / 4 - 1 = μ - 1 / 4 - 1 / 2 by ring, show μ - 1 / 4 = μ + 1 / 4 - 1 / 2 by ring]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul]
  unfold wJ
  rw [show μ + 1 / 4 - 1 = μ - 1 / 4 - 1 / 2 by ring, show μ - 1 / 4 = μ + 1 / 4 - 1 / 2 by ring]
  have h3 : (t : ℂ) ^ (-(μ + 1 / 4)) = (t : ℂ)⁻¹ * ((t : ℂ) ^ (μ + 1 / 4 - 1 / 2 - 1 / 2))⁻¹ := by
    rw [← Complex.cpow_neg, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ htC]
    congr 1; ring
  rw [Complex.real_smul, h3]
  push_cast
  ring

lemma whittakerW_quarter_eq (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    whittakerW (1 / 4) μ t =
      (t : ℂ) ^ (1 / 4 : ℂ) * Complex.exp (-(t : ℂ) / 2) * wJ μ t / Complex.Gamma (μ + 1 / 4) := by
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold whittakerW
  rw [show μ - 1 / 4 + 1 / 2 = μ + 1 / 4 by ring, show μ - (1 / 4 : ℂ) - 1 / 2 = μ - 1 / 4 - 1 / 2 by ring,
    show μ + (1 / 4 : ℂ) - 1 / 2 = μ + 1 / 4 - 1 / 2 by ring, wJ_scaling μ ht]
  have : (t : ℂ) ^ (μ + 1 / 2) * (t : ℂ) ^ (-(μ + 1 / 4)) = (t : ℂ) ^ (1 / 4 : ℂ) := by
    rw [← Complex.cpow_add _ _ htC]; congr 1; ring
  rw [← this]; ring

lemma tendsto_wJ (μ : ℂ) (ha : 0 < (μ + 1 / 4).re) (hb : μ.re ≤ 1 / 4) :
    Tendsto (wJ μ) atTop (𝓝 (Complex.Gamma (μ + 1 / 4))) := by
  have hint := Complex.GammaIntegral_convergent ha
  have hint' : Integrable (fun r : ℝ => Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1))
      (volume.restrict (Ioi 0)) := by
    refine hint.congr (Filter.Eventually.of_forall fun r => ?_)
    simp [Complex.ofReal_exp]
  have hG : Complex.Gamma (μ + 1 / 4) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1) := by
    rw [Complex.Gamma_eq_integral ha]
    unfold Complex.GammaIntegral
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp [Complex.ofReal_exp]
  rw [hG]
  unfold wJ
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => ‖Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1)‖) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact (by fun_prop : Measurable fun r : ℝ => Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1) *
      (1 + (r : ℂ) / (t : ℂ)) ^ (μ - 1 / 4)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr : 0 < r := hr
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have : (1 + (r : ℂ) / (t : ℂ)) = ((1 + r / t : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h0 : 0 ≤ r / t := by positivity
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    simp; linarith
  · exact hint'.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h0 : Tendsto (fun t : ℝ => ((r / t : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := r)) (tendsto_id (α := ℝ)))
      rw [Complex.ofReal_zero] at this
      exact this
    have h1 : Tendsto (fun t : ℝ => (1 + ((r / t : ℝ) : ℂ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add h0
    have h2 := ((continuousAt_cpow_const (b := μ - 1 / 4) (by simp)).tendsto).comp h1
    simp only [Complex.one_cpow] at h2
    have h3 := (tendsto_const_nhds (x := Complex.exp (-(r : ℂ)) * (r : ℂ) ^ (μ + 1 / 4 - 1))).mul h2
    simp only [mul_one] at h3
    refine h3.congr (fun t => ?_)
    simp [Complex.ofReal_div]

/-- **S4c.** `Wh` is positive for large `v` (`W_{κ,μ}(t) ~ t^κ e^{−t/2}`). -/
theorem Wh_pos (lam : ℝ) (hlam : 0 < lam) : ∃ V : ℝ, ∀ v : ℝ, V < v → 0 < Wh lam v := by
  obtain ⟨h0, h1, -⟩ := nu_facts lam hlam
  set μ := whitIndex lam with hμ
  have hμre : μ.re = (Complex.sqrt (1 / 4 - (lam : ℂ))).re / 2 := by simp [hμ, whitIndex]
  have ha : 0 < (μ + 1 / 4).re := by simp; rw [hμre]; linarith
  have hb : μ.re ≤ 1 / 4 := by rw [hμre]; linarith
  have hG : Complex.Gamma (μ + 1 / 4) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  have hT := tendsto_wJ μ ha hb
  have hT2 : Tendsto (fun v : ℝ => wJ μ (4 * Real.pi * v) / Complex.Gamma (μ + 1 / 4)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun v : ℝ => 4 * Real.pi * v) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have := (hT.comp h4).div_const (Complex.Gamma (μ + 1 / 4))
    rwa [div_self hG] at this
  have hre : Tendsto (fun v : ℝ => (wJ μ (4 * Real.pi * v) / Complex.Gamma (μ + 1 / 4)).re) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp hT2
    rw [Complex.one_re] at this
    exact this
  obtain ⟨V, hV⟩ := (eventually_atTop.1 ((hre.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))))
  refine ⟨max V 1, fun v hv => ?_⟩
  have hv1 : 1 < v := lt_of_le_of_lt (le_max_right _ _) hv
  have hv0 : 0 < v := by linarith
  have hVv := hV v (lt_of_le_of_lt (le_max_left _ _) hv).le
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  have ht : 0 < 4 * Real.pi * v := by positivity
  have hEq : (v : ℂ) ^ (-(1 / 4 : ℂ)) * whittakerW (1 / 4) μ (4 * Real.pi * v) =
      (((4 * Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) *
        (wJ μ (4 * Real.pi * v) / Complex.Gamma (μ + 1 / 4)) := by
    rw [whittakerW_quarter_eq μ ht]
    have e1 : ((4 * Real.pi * v : ℝ) : ℂ) ^ (1 / 4 : ℂ) =
        (((4 * Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (1 / 4 : ℂ) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hv0.le,
        Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have e2 : Complex.exp (-((4 * Real.pi * v : ℝ) : ℂ) / 2) = ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have e3 : (v : ℂ) ^ (-(1 / 4 : ℂ)) * (v : ℂ) ^ (1 / 4 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hvC]; simp
    rw [e1, e2]
    calc (v : ℂ) ^ (-(1 / 4 : ℂ)) * ((((4 * Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (v : ℂ) ^ (1 / 4 : ℂ) *
          ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) * wJ μ (4 * Real.pi * v) / Complex.Gamma (μ + 1 / 4))
        = ((v : ℂ) ^ (-(1 / 4 : ℂ)) * (v : ℂ) ^ (1 / 4 : ℂ)) * ((((4 * Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          ((Real.exp (-2 * Real.pi * v) : ℝ) : ℂ) * wJ μ (4 * Real.pi * v) / Complex.Gamma (μ + 1 / 4)) := by ring
      _ = _ := by rw [e3]; push_cast; ring
  unfold Wh
  rw [hEq, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) (by linarith)

end DirichletWeylBound.POS.Unit.Xi
