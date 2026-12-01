module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinEdges
open Complex Real MeasureTheory Set Filter QuadraticMellinKernel
open scoped Topology ContDiff

lemma continuous_critical {q : ℕ} [NeZero q] (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    Continuous (fun t : ℝ => kernel q φ ψ (EisensteinCriticalDomain.criticalPoint t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h1 : EisensteinCriticalDomain.criticalPoint t ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
  have hp := QuadraticMellinPair.differentiable_regularPair q (NeZero.ne q) ψ hψ hc hψs
    (s := EisensteinCriticalDomain.criticalPoint t) (by simp) h1
  have hm := ((CompactScalarMellin.differentiable hφ ha hφs) _).comp
    (EisensteinCriticalDomain.criticalPoint t) differentiableAt_id.neg
  exact (hm.mul hp).continuousAt.comp (f := EisensteinCriticalDomain.criticalPoint)
    (by unfold EisensteinCriticalDomain.criticalPoint; fun_prop)

lemma continuous_vertical {q : ℕ} [NeZero q] (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (hψ : Continuous ψ) {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d)
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≠ 1) :
    Continuous (fun t : ℝ => kernel q φ ψ ((σ : ℂ) + I * t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h1 : (σ : ℂ) + I * t ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    apply hσ1
    simpa using hh
  have hp := QuadraticMellinPair.differentiable_regularPair q (NeZero.ne q) ψ hψ hc hψs
    (s := (σ : ℂ) + I * t) (by simpa using hσ) h1
  have hm := ((CompactScalarMellin.differentiable hφ ha hφs) _).comp
    ((σ : ℂ) + I * t) differentiableAt_id.neg
  exact (hm.mul hp).continuousAt.comp (f := fun t : ℝ => (σ : ℂ) + I * t)
    (by fun_prop)

lemma integrable_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d)
    {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≠ 1) (hσu : σ ≤ 5 / 4) :
    Integrable (fun t : ℝ => kernel q φ ψ ((σ : ℂ) + I * t)) := by
  have hcont := continuous_vertical (q := q) φ ψ hφ.continuous hψ ha hc hφs hψs hσ.le hσ1
  have hi : Integrable (fun t : ℝ => 1 / (1 + |t|) ^ 2) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < ((2 : ℕ) : ℝ))
    simpa only [Real.norm_eq_abs, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, one_div] using h
  obtain ⟨C, hC, hb⟩ := QuadraticMellinKernel.exists_horizontal_bound φ ψ hφ hψ ha hc hφs hψs
  have hout : IntegrableOn (fun t : ℝ => kernel q φ ψ ((σ : ℂ) + I * t)) (Icc (-1 : ℝ) 1)ᶜ := by
    apply (hi.const_mul (C * ScatteringHorizontalBound.weight σ)).integrableOn.mono'
      hcont.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have ht1 : 1 ≤ |t| := by
      by_contra hh
      have hh' := abs_lt.mp (lt_of_not_ge hh)
      exact ht ⟨hh'.1.le, hh'.2.le⟩
    simpa only [mul_one_div] using hb q χ hχ σ t hσ hσu ht1
  simpa only [union_compl_self, integrableOn_univ] using
    (hcont.continuousOn.integrableOn_compact (K := Icc (-1 : ℝ) 1) isCompact_Icc).union hout

/-- The actual full critical weak-synthesis integral is a genuine Bochner integral. -/
lemma integrable_critical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    Integrable (fun t : ℝ => kernel q φ ψ (EisensteinCriticalDomain.criticalPoint t)) := by
  have hi : Integrable (fun t : ℝ => mellin φ (-EisensteinCriticalDomain.criticalPoint t)) := by
    have h := (CompactScalarMellinDecay.integrable_vertical hφ ha hφs (-(1 / 2))).comp_neg
    convert h using 1
    funext t
    congr 1
    unfold EisensteinCriticalDomain.criticalPoint
    push_cast
    ring
  obtain ⟨C, hC, hb⟩ := QuadraticPairBounds.exists_critical_bound ψ hψ hc hψs
  apply (hi.norm.mul_const C).mono'
    (continuous_critical φ ψ hφ.continuous hψ ha hc hφs hψs).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    rw [kernel, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb q χ hχ t) (norm_nonneg _))

lemma exists_horizontal_bound (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d)
    {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 5 / 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ t : ℝ, 1 ≤ |t| → ‖VerticalContour.horizontalIntegral (kernel q φ ψ) u v t‖ ≤
        A / (1 + |t|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := QuadraticMellinKernel.exists_horizontal_bound φ ψ hφ hψ ha hc hφs hψs
  have hw : IntegrableOn ScatteringHorizontalBound.weight (Ioo u v) :=
    ScatteringHorizontalBound.integrable_weight.mono_set (fun x hx => ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩)
  have hw0 : 0 ≤ ∫ x in Ioo u v, ScatteringHorizontalBound.weight x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ScatteringHorizontalBound.weight_nonneg (hu.trans hx.1.le)
  refine ⟨C * (∫ x in Ioo u v, ScatteringHorizontalBound.weight x), mul_nonneg hC hw0, ?_⟩
  intro q _ χ hχ t ht
  rw [VerticalContour.horizontalIntegral, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ x in Ioo u v, C * ScatteringHorizontalBound.weight x / (1 + |t|) ^ 2 := by
      apply norm_integral_le_of_norm_le ((hw.const_mul C).div_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simpa only [mul_comm (t : ℂ) I] using hb q χ hχ x t (hu.trans_lt hx.1) (hx.2.le.trans hv) ht
    _ = _ := by simp_rw [div_eq_mul_inv]; rw [integral_mul_const, integral_const_mul]

/-- Both actual horizontal edges tend to zero; the critical-distance singularity has already been integrated. -/
lemma horizontal_tendsto_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d)
    {u v : ℝ} (hu : 1 / 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 5 / 4)
    {l : Filter ℝ} (habs : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (VerticalContour.horizontalIntegral (kernel q φ ψ) u v) l (𝓝 0) := by
  obtain ⟨A, hA, hb⟩ := exists_horizontal_bound φ ψ hφ hψ ha hc hφs hψs hu huv hv
  apply squeeze_zero_norm'
  · filter_upwards [habs.eventually_ge_atTop 1] with t ht
    exact hb q χ hχ t ht
  · have hi := tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop habs)
    simpa only [Function.comp_def, div_eq_mul_inv, inv_pow, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hi.pow 2).const_mul A

end DirichletWeylBound.QuadraticMellinEdges
