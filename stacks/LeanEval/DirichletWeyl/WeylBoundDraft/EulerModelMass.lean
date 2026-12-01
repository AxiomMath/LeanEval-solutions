module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEulerClassification
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EulerModelMass
open Set MeasureTheory WeakEulerClassification
open scoped Topology

/-- Actual squared model mass is integrable on every positive finite band. -/
theorem integrable_band (A B : ℂ) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y => ‖model A B y‖^2) (Icc a b) := by
  have hc : ContinuousOn (model A B) (Ioi 0) := by
    exact ((continuousOn_id.pow 3).smul continuousOn_const).add
      ((continuousOn_const.div (continuousOn_id.pow 2)
        (fun y hy => pow_ne_zero 2 (ne_of_gt hy))).smul continuousOn_const)
  exact ((hc.mono (fun _ hy => lt_of_lt_of_le ha hy.1)).norm.pow 2).integrableOn_compact isCompact_Icc

/-- Conversion of the actual finite model mass bound from extended to real integrals. -/
theorem integral_bound (A B : ℂ) {a b K : ℝ} (ha : 0 < a) (hK : 0 ≤ K)
    (h : (∫⁻ y in Icc a b, ENNReal.ofReal (‖model A B y‖^2)) ≤ ENNReal.ofReal K) :
    (∫ y in Icc a b, ‖model A B y‖^2) ≤ K := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_band A B ha)
    (Filter.Eventually.of_forall fun y => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp h

theorem norm_sub_sq (u v : ℂ) : ‖u-v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  have h := norm_sub_le u v
  have h0 := norm_nonneg (u-v)
  nlinarith [sq_nonneg (‖u‖-‖v‖), norm_nonneg u, norm_nonneg v]

/-- The negative-power coefficient is bounded by model mass at each small height. -/
theorem coefficient_pointwise (A B : ℂ) {a y : ℝ} (ha : 0 < a) (hy : y ∈ Icc a (2*a)) :
    ‖B‖^2 ≤ 32*a^4*‖model A B y‖^2 + 2048*a^10*‖A‖^2 := by
  have hyp : 0 < y := lt_of_lt_of_le ha hy.1
  have he : B = y^2 • model A B y - y^5 • A := by
    simp only [model, smul_add, smul_smul]
    have h1 : y^2 * y^3 = y^5 := by ring
    have h2 : y^2 * (1/y^2) = 1 := by field_simp
    rw [h1,h2,one_smul]
    abel
  have h := norm_sub_sq (y^2 • model A B y) (y^5 • A)
  rw [← he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg y), abs_of_nonneg (pow_nonneg hyp.le 5)] at h
  have h4 : y^4 ≤ (2*a)^4 := pow_le_pow_left₀ hyp.le hy.2 4
  have h10 : y^10 ≤ (2*a)^10 := pow_le_pow_left₀ hyp.le hy.2 10
  have hh4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖model A B y‖)
  have hh10 := mul_le_mul_of_nonneg_right h10 (sq_nonneg ‖A‖)
  nlinarith

/-- Constant integrals on the real dyadic band have exactly its width a. -/
theorem integral_const_band (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ _y in Icc a (2*a), c) = a*c := by
  simp [integral_const, show 2*a-a=a by ring, ha.le, smul_eq_mul]

/-- Integrating the pointwise coefficient estimate gives a quantitative small-band estimate. -/
theorem coefficient_integral (A B : ℂ) {a : ℝ} (ha : 0 < a) :
    a*‖B‖^2 ≤ 32*a^4*(∫ y in Icc a (2*a), ‖model A B y‖^2) +
      2048*a^11*‖A‖^2 := by
  have hi := integrable_band A B (b := 2*a) ha
  have h := setIntegral_mono_on (integrable_const (‖B‖^2))
    ((hi.const_mul (32*a^4)).add (integrable_const (2048*a^10*‖A‖^2)))
    measurableSet_Icc (fun y hy => coefficient_pointwise A B ha hy)
  simp only [Pi.add_apply] at h
  rw [integral_const_band _ ha, integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_band _ ha] at h
  linarith

end DirichletWeylBound.EulerModelMass
