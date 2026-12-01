module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelAdjointMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticLevelOneFricke
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffLogProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickePoincareSupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticChannelCutoff
open Complex MeasureTheory Set CompactQuotientL2 PositiveHeightCutoff
open QuadraticChannelAdjoint QuadraticChannelAdjointMean
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)

include hχ in
/-- Actual cutoff pairings for the bounded adjoint follow from its proved horizontal mean. -/
lemma inner_logClass (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0)
    (N : ℕ) (s : ℂ) :
    inner ℂ F (PoincareDomainL2.value χ 0 (power N s)
      (continuous_power N s) (one_div_pos.mpr (radius_pos N)) (support_power N s)) =
      ∫ r : ℝ, (cutoff N (Real.exp r):ℂ) * Complex.exp ((s-1/2)*(r:ℂ)) *
        conj (restriction χ F r) := by
  have he : inner ℂ (restriction χ F) (CutoffLogProfile.logClass N s) =
      inner ℂ (physicalAdjoint χ F)
        (PositiveComplexL2Tests.toLp (CutoffLogProfile.test N s)) := by
    change inner ℂ (restriction χ F) (LogarithmicL2Unitary.equiv _) = _
    simpa only [LinearIsometryEquiv.apply_symm_apply, physicalAdjoint, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] using
      (LogarithmicL2Unitary.equiv.inner_map_map (LogarithmicL2Unitary.equiv.symm (restriction χ F))
        (PositiveComplexL2Tests.toLp (CutoffLogProfile.test N s)))
  have hi : inner ℂ (restriction χ F) (CutoffLogProfile.logClass N s) =
      ∫ r : ℝ, (cutoff N (Real.exp r):ℂ) * Complex.exp ((s-1/2)*(r:ℂ)) *
        conj (restriction χ F r) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [CutoffLogProfile.logClass_ae N s] with r hr
    rw [RCLike.inner_apply, hr]
  rw [← hi, he, OriginalPoincareCoefficient.inner_eq_mode, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PositiveComplexL2Tests.toLp_ae (CutoffLogProfile.test N s),
    physicalAdjoint_ae χ hχ F hF, ae_restrict_mem measurableSet_Ioi] with y hy hf hp
  rw [RCLike.inner_apply, hy, hf, map_div₀, starRingEnd_self_apply, Complex.conj_ofReal,
    InfinityIncompleteSeries.conj_mode_zero]
  change power N s y / (y:ℂ)^2 * OriginalChannelAdjointMean.originalMean χ F y =
    power N (s-1) y * (OriginalChannelAdjointMean.originalMean χ F y / (y:ℂ))
  rw [← CutoffLogProfile.height_mul N s y]
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne']

include hχ in
lemma poincare_upper_support {n : ℤ} (hn : n ≠ 0) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Icc a b) :
    ∀ᵐ r ∂volume, Real.log (max b (1/a)) < r →
      restriction χ (PoincareDomainL2.value χ n φ hφ ha hs) r = 0 := by
  have hm := LogarithmicMeasure.quasi_exp.ae
    (OriginalPoincareUpperSupport.mean_upper_support χ n φ hφ ha hs)
  filter_upwards [restriction_ae χ hχ (PoincareDomainL2.value χ n φ hφ ha hs)
    (QuadraticPoincareConstant.inner_poincare χ hχ hn φ hφ ha hs), hm] with r hr hm
  intro h
  have hB : 0 < max b (1/a) := (one_div_pos.mpr ha).trans_le (le_max_right _ _)
  have hb : max b (1/a) < Real.exp r := by
    rw [← Real.exp_log hB]
    exact Real.exp_lt_exp.mpr h
  rw [hr]
  simp only [LogarithmicL2Functions.lift, hm hb, map_zero, zero_div, mul_zero]

include hχ in
lemma fricke_upper_support (hq : q ≠ 1) {n : ℤ} (hn : n ≠ 0)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    ∀ᵐ r ∂volume, Real.log (1/((q:ℝ)*a)) < r →
      restriction (χ⁻¹) (OriginalFricke.operator χ (PoincareDomainL2.value χ n φ hφ ha hs)) r = 0 := by
  have hqpos : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hB : 0 < 1/((q:ℝ)*a) := one_div_pos.mpr (mul_pos hqpos ha)
  have hm := LogarithmicMeasure.quasi_exp.ae
    (OriginalFrickePoincareSupport.mean_upper_support χ n φ hφ ha hs hq)
  have hF : inner ℂ (QuadraticConstantVector.oneVector q)
      (OriginalFricke.operator χ (PoincareDomainL2.value χ n φ hφ ha hs)) = 0 := by
    rw [QuadraticPoincareConstant.inner_fricke χ hχ]
    exact QuadraticPoincareConstant.inner_poincare χ hχ hn φ hφ ha hs
  filter_upwards [restriction_ae (χ⁻¹) (QuadraticPoincareConstant.inverse_quadratic χ hχ)
    (OriginalFricke.operator χ (PoincareDomainL2.value χ n φ hφ ha hs)) hF, hm] with r hr hm
  intro h
  have hb : 1/((q:ℝ)*a) < Real.exp r := by
    rw [← Real.exp_log hB]
    exact Real.exp_lt_exp.mpr h
  rw [hr]
  simp only [LogarithmicL2Functions.lift, hm hb, map_zero, zero_div, mul_zero]

/-- A true upper-height bound, retaining the exceptional modular branch at level one. -/
def frickeHeight (q : ℕ) (a b : ℝ) : ℝ :=
  if q = 1 then Real.log (max b (1/a)) else Real.log (1/((q:ℝ)*a))

include hχ in
lemma fricke_upper_support_all {n : ℤ} (hn : n ≠ 0) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Icc a b) :
    ∀ᵐ r ∂volume, frickeHeight q a b < r →
      restriction (χ⁻¹) (OriginalFricke.operator χ (PoincareDomainL2.value χ n φ hφ ha hs)) r = 0 := by
  by_cases hq : q = 1
  · subst q
    have hi : χ⁻¹ = χ := Subsingleton.elim _ _
    simp only [frickeHeight, QuadraticLevelOneFricke.operator, hi]
    exact poincare_upper_support χ hχ hn φ hφ ha hs
  · simpa only [frickeHeight, ite_eq_right hq] using fricke_upper_support χ hχ hq hn φ hφ ha hs

end DirichletWeylBound.QuadraticChannelCutoff
