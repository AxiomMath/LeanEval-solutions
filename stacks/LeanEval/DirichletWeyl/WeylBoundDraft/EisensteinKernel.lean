module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinKernel

open MeasureTheory Complex NonholomorphicEisenstein PoincareFourier
open scoped ENNReal NNReal

/-- Universal real-line kernel in the Eisenstein constant term. -/
def unitKernel (s : ℂ) (v : ℝ) : ℂ := ((1+v^2 : ℝ) : ℂ)^(-s)

theorem continuous_unitKernel (s : ℂ) : Continuous (unitKernel s) := by
  apply Continuous.cpow (by fun_prop) continuous_const
  intro v
  exact ofReal_mem_slitPlane.mpr (by positivity)

theorem norm_unitKernel (s : ℂ) (v : ℝ) : ‖unitKernel s v‖ = (1+v^2)^(-s.re) := by
  rw [unitKernel,norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]

/-- Absolute convergence on the full kernel half-plane Re(s)>1/2. -/
theorem integrable_unitKernel {s : ℂ} (hs : 1/2 < s.re) : Integrable (unitKernel s) := by
  have h : Integrable (fun v : ℝ => (1+v^2)^(-s.re)) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2*s.re) (by simp only [Module.finrank_self, Nat.cast_one]; linarith)
    simpa only [Real.norm_eq_abs,sq_abs,show -(2*s.re)/2 = -s.re by ring] using h
  exact h.mono' (continuous_unitKernel s).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v => (norm_unitKernel s v).le))

/-- Actual zero-mode height kernel, before evaluating its real-line integral. -/
def powerKernel (s : ℂ) (C y v : ℝ) : ℂ := ((y/(C^2*(v^2+y^2)) : ℝ) : ℂ)^s

theorem kernel_zero_modes (s : ℂ) (C y v : ℝ) :
    kernel 0 0 (heightPower s) C y v = powerKernel s C y v := by
  simp [kernel,phase,heightPower,powerKernel]

/-- Exact positive-height scaling; no extra modular Jacobian is inserted. -/
theorem powerKernel_scale (s : ℂ) {C y : ℝ} (hC : C ≠ 0) (hy : 0 < y) (v : ℝ) :
    powerKernel s C y v = ((1/(C^2*y) : ℝ) : ℂ)^s * unitKernel s (v/y) := by
  have hv : 0 < 1+(v/y)^2 := by positivity
  have hd : 0 < v^2+y^2 := by nlinarith [sq_nonneg v]
  have he : y/(C^2*(v^2+y^2)) = (1/(C^2*y))*(1+(v/y)^2)⁻¹ := by
    field_simp
    ring
  rw [powerKernel,he,ofReal_mul,mul_cpow_ofReal_nonneg (by positivity) (inv_nonneg.mpr hv.le),
    ofReal_inv,inv_cpow_ofReal_nonneg hv.le,← cpow_neg]
  rfl

theorem integrable_powerKernel {s : ℂ} (hs : 1/2 < s.re) {C y : ℝ}
    (hC : C ≠ 0) (hy : 0 < y) : Integrable (powerKernel s C y) := by
  change Integrable (fun v => powerKernel s C y v)
  simp_rw [powerKernel_scale s hC hy,div_eq_mul_inv]
  exact ((integrable_unitKernel hs).comp_mul_right' (inv_ne_zero hy.ne')).const_mul _

theorem integral_powerKernel_scale (s : ℂ) {C y : ℝ} (hC : C ≠ 0) (hy : 0 < y) :
    (∫ v : ℝ, powerKernel s C y v) =
      ((1/(C^2*y) : ℝ) : ℂ)^s * (y : ℂ) * ∫ v : ℝ, unitKernel s v := by
  simp_rw [powerKernel_scale s hC hy,div_eq_mul_inv]
  rw [integral_const_mul,Measure.integral_comp_mul_right]
  simp only [inv_inv,abs_of_pos hy,Complex.real_smul]
  ring

/-- Laplace representation used to evaluate the universal constant-term kernel. -/
def laplaceKernel (s : ℂ) (x t : ℝ) : ℂ :=
  (t : ℂ)^(s-1) * Complex.exp (-((1+x^2 : ℝ) : ℂ)*(t : ℂ))

theorem measurable_laplaceKernel (s : ℂ) :
    Measurable (fun p : ℝ × ℝ => laplaceKernel s p.1 p.2) := by
  unfold laplaceKernel
  fun_prop

theorem norm_laplaceKernel (s : ℂ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖laplaceKernel s x t‖ = t^(s.re-1)*Real.exp (-(1+x^2)*t) := by
  rw [laplaceKernel,norm_mul,norm_cpow_eq_rpow_re_of_pos ht,norm_exp]
  simp [-ofReal_pow]

theorem integrable_laplace_t {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    IntegrableOn (laplaceKernel s x) (Set.Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => t^(s.re-1)*Real.exp (-(1+x^2)*t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := s.re-1) (p := 1) (b := 1+x^2) (by linarith) zero_lt_one (by positivity)
  apply h.mono'
  · exact ((measurable_laplaceKernel s).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (norm_laplaceKernel s x ht).le

theorem integral_norm_laplace_t {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), ‖laplaceKernel s x t‖) =
      (1+x^2)^(-s.re)*Real.Gamma s.re := by
  rw [integral_congr_ae (show (fun t => ‖laplaceKernel s x t‖) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t => t^(s.re-1)*Real.exp (-(1+x^2)*t)) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_laplaceKernel s x ht)]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity : 0 < 1+x^2)
  simp only [neg_mul] at h ⊢
  rw [h,one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]

/-- Joint absolute integrability proves the Laplace/Gaussian interchange. -/
theorem integrable_laplace {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (fun p : ℝ × ℝ => laplaceKernel s p.1 p.2)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
  apply (integrable_prod_iff (measurable_laplaceKernel s).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun x => integrable_laplace_t (by linarith) x)
  · have h : Integrable (fun x : ℝ => (1+x^2)^(-s.re)) :=
      (integrable_unitKernel hs).norm.congr (Filter.Eventually.of_forall (norm_unitKernel s))
    refine (h.mul_const (Real.Gamma s.re)).congr (Filter.Eventually.of_forall fun x => ?_)
    exact (integral_norm_laplace_t (by linarith) x).symm

theorem integral_laplace_t {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), laplaceKernel s x t) = unitKernel s x * Gamma s := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (by positivity : 0 < 1+x^2)
  simp only [laplaceKernel,neg_mul] at h ⊢
  rw [h,one_div,inv_cpow_ofReal_nonneg (by positivity),← cpow_neg]
  rfl

theorem integral_laplace_x (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, laplaceKernel s x t) =
      (Real.sqrt Real.pi : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ)^((s-1/2)-1) := by
  have hex (x : ℝ) : -((1+x^2 : ℝ) : ℂ)*(t : ℂ) =
      -(t : ℂ) + (-(t : ℂ)*(x : ℂ)^2) := by push_cast; ring
  simp_rw [laplaceKernel,hex,Complex.exp_add]
  rw [integral_const_mul,integral_const_mul,integral_gaussian_complex (by exact ht)]
  have hp : (Real.pi : ℂ)^(1/2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    have h := Complex.ofReal_cpow Real.pi_pos.le (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow] at h
    simpa using h.symm
  rw [div_cpow_ofReal_nonneg Real.pi_pos.le ht.le,hp,div_eq_mul_inv,← cpow_neg,
    ← Complex.ofReal_neg,← Complex.ofReal_exp]
  have he : (t : ℂ)^(s-1) * (t : ℂ)^(-(1/2 : ℂ)) = (t : ℂ)^((s-1/2)-1) := by
    rw [← cpow_add _ _ (by exact_mod_cast ht.ne')]
    congr 1
    ring
  calc
    _ = (Real.sqrt Real.pi : ℂ) * ((Real.exp (-t) : ℝ) : ℂ) *
      ((t : ℂ)^(s-1) * (t : ℂ)^(-(1/2 : ℂ))) := by ring
    _ = _ := by rw [he]

/-- Exact Gamma evaluation of the real-line kernel, with a proved absolutely convergent swap. -/
theorem integral_unitKernel {s : ℂ} (hs : 1/2 < s.re) :
    (∫ v : ℝ, unitKernel s v) = (Real.sqrt Real.pi : ℂ) * Gamma (s-1/2) / Gamma s := by
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  apply (eq_div_iff hΓ).mpr
  have hf := integral_integral_swap (f := laplaceKernel s) (integrable_laplace hs)
  simp_rw [integral_laplace_t (by linarith : 0 < s.re)] at hf
  rw [integral_mul_const] at hf
  rw [hf]
  trans ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt Real.pi : ℂ) *
    (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ)^((s-1/2)-1))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [integral_laplace_x s ht]
    ring
  rw [integral_const_mul]
  change (Real.sqrt Real.pi : ℂ) * Complex.GammaIntegral (s-1/2) = _
  rw [← Complex.Gamma_eq_integral (by norm_num; linarith : 0 < (s-1/2).re)]

/-- Exact complex-power normalization for positive modulus and height. -/
theorem scale_prefactor (s : ℂ) {C y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    ((1/(C^2*y) : ℝ) : ℂ)^s * (y : ℂ) = (y : ℂ)^(1-s) / (C : ℂ)^(2*s) := by
  have hC2 : ((C^2 : ℝ) : ℂ)^s = (C : ℂ)^(2*s) := by
    simpa only [Real.rpow_two,ofReal_ofNat] using
      (Complex.cpow_mul_ofReal_nonneg hC.le (2 : ℝ) s).symm
  rw [ofReal_div,div_cpow_ofReal_nonneg zero_le_one (by positivity),ofReal_one,one_cpow,
    ofReal_mul,mul_cpow_ofReal_nonneg (sq_nonneg C) hy.le,hC2,
    cpow_sub 1 s (by exact_mod_cast hy.ne'),cpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The exact real-line integral occurring in the genuine zeroth Fourier coefficient. -/
theorem integral_powerKernel {s : ℂ} (hs : 1/2 < s.re) {C y : ℝ} (hC : 0 < C) (hy : 0 < y) :
    (∫ v : ℝ, powerKernel s C y v) =
      ((Real.sqrt Real.pi : ℂ) * Gamma (s-1/2) / Gamma s) * (y : ℂ)^(1-s) / (C : ℂ)^(2*s) := by
  rw [integral_powerKernel_scale s hC.ne' hy,scale_prefactor s hC hy,integral_unitKernel hs]
  ring

end DirichletWeylBound.EisensteinKernel
