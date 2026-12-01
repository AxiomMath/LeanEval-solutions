module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLComplexOrderBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy
public import Mathlib.Analysis.Analytic.IsolatedZeros

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLComplexForward
open Complex Set MeasureTheory Filter

/-- Unconjugated KL integral; the original Hermitian transform is treated separately. -/
def value (f : ℝ→ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Ioi 0, f x*BesselK.K (I*z) x/(x:ℂ)

def strip : Set ℂ := {z | |z.im|<1}
lemma isOpen_strip : IsOpen strip := isOpen_lt Complex.continuous_im.abs continuous_const
lemma convex_strip : Convex ℝ strip := by
  have he : strip=Complex.im ⁻¹' Ioo (-1) 1 := by
    ext z
    change |z.im|<1 ↔ -1<z.im ∧ z.im<1
    exact abs_lt
  rw [he]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
lemma real_mem (t : ℝ) : (t:ℂ)∈strip := by simp [strip]

lemma continuous_integrand {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) (z : ℂ) :
    ContinuousOn (fun x : ℝ => f x*BesselK.K (I*z) x/(x:ℂ)) (Ioi 0) := by
  apply (hf.mul (BesselK.differentiableOn_K_x (I*z)).continuousOn).div
    Complex.continuous_ofReal.continuousOn
  exact fun x hx => Complex.ofReal_ne_zero.mpr hx.ne'

lemma norm_integrand_le {f : ℝ→ℂ} {z : ℂ} (hz : z∈strip) {x : ℝ} (hx : 0<x) :
    ‖f x*BesselK.K (I*z) x/(x:ℂ)‖≤2*(‖f x‖/x^2) := by
  have hν : |(I*z).re|≤1 := by simpa only [I_mul_re,abs_neg] using hz.le
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ (‖f x‖*(2/x))/x := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (KLComplexOrderBound.norm_K_le hν hx) (norm_nonneg _)) hx.le
    _ = _ := by ring

lemma integrable {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn (fun x : ℝ => ‖f x‖/x^2) (Ioi 0)) {z : ℂ} (hz : z∈strip) :
    IntegrableOn (fun x : ℝ => f x*BesselK.K (I*z) x/(x:ℂ)) (Ioi 0) := by
  apply (hi.const_mul 2).mono' ((continuous_integrand hf z).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_integrand_le hz hx

/-- True holomorphy from an actual integrable spatial moment and pointwise entire order dependence. -/
theorem analytic {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn (fun x : ℝ => ‖f x‖/x^2) (Ioi 0)) :
    AnalyticOnNhd ℂ (value f) strip := by
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun z (x : ℝ) => f x*BesselK.K (I*z) x/(x:ℂ))
    (fun z => (continuous_integrand hf z).aestronglyMeasurable measurableSet_Ioi) isOpen_strip
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (((BesselK.differentiable_K_order hx).comp
      (by fun_prop : Differentiable ℂ (fun z : ℂ => I*z))).const_mul (f x)).div_const (x:ℂ)
      |>.differentiableOn
  · intro K hK hsub
    refine ⟨fun x => 2*(‖f x‖/x^2),hi.const_mul 2,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    exact norm_integrand_le (hsub hz) hx

/-- Agreement on the actual real axis determines the holomorphic transform throughout the strip. -/
theorem eqOn_of_real {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn (fun x : ℝ => ‖f x‖/x^2) (Ioi 0)) {h : ℂ→ℂ}
    (hh : AnalyticOnNhd ℂ h strip) (he : ∀t : ℝ,value f (t:ℂ)=h (t:ℂ)) :
    EqOn (value f) h strip := by
  apply (analytic hf hi).eqOn_of_preconnected_of_mem_closure hh convex_strip.isPreconnected
    (z₀:=(0:ℂ)) (real_mem 0)
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε/2:ℝ):ℂ),⟨he _,?_⟩,?_⟩
  · simp only [mem_singleton_iff]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  · simp only [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/2)]
    linarith

end DirichletWeylBound.KLComplexForward
