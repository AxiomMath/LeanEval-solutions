module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKProductHyperbolic
public import Mathlib.MeasureTheory.Integral.Gamma

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKProductKernel
open Complex MeasureTheory Set

/-- The actual product of the two defining Bessel integrands. -/
def kernel (mu nu s : ℂ) (x : ℝ) (p : ℝ×ℝ) : ℂ :=
  (x:ℂ)^(s-1)*BesselK.integrand mu x p.1*BesselK.integrand nu x p.2

lemma denominator_pos (p : ℝ×ℝ) : 0<Real.cosh p.1+Real.cosh p.2 :=
  add_pos (Real.cosh_pos _) (Real.cosh_pos _)

lemma kernel_eq (mu nu s : ℂ) (x : ℝ) (p : ℝ×ℝ) :
    kernel mu nu s x p=Complex.exp (mu*(p.1:ℂ)+nu*(p.2:ℂ)) *
      ((x:ℂ)^(s-1)*Complex.exp (-((Real.cosh p.1+Real.cosh p.2:ℝ):ℂ)*(x:ℂ))) := by
  simp only [kernel,BesselK.integrand,←Complex.ofReal_cosh]
  rw [mul_assoc,←Complex.exp_add,mul_comm (Complex.exp _) _,mul_assoc,←Complex.exp_add]
  push_cast
  congr 2
  ring

lemma norm_kernel (mu nu s : ℂ) {x : ℝ} (hx : 0<x) (p : ℝ×ℝ) :
    ‖kernel mu nu s x p‖=Real.exp (mu.re*p.1+nu.re*p.2)*
      (x^(s.re-1)*Real.exp (-(Real.cosh p.1+Real.cosh p.2)*x)) := by
  rw [kernel_eq,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_hyperbolic (mu nu s : ℂ) (p : ℝ×ℝ) :
    ‖BesselKProductHyperbolic.kernel mu nu s p‖=
      Real.exp (mu.re*p.1+nu.re*p.2)*(Real.cosh p.1+Real.cosh p.2)^(-s.re) := by
  rw [BesselKProductHyperbolic.kernel,norm_mul,Complex.norm_exp]
  rw [show (Real.cosh p.1:ℂ)+Real.cosh p.2=((Real.cosh p.1+Real.cosh p.2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (denominator_pos p)]
  simp

lemma measurable (mu nu s : ℂ) :
    Measurable (Function.uncurry (kernel mu nu s)) := by
  unfold Function.uncurry kernel BesselK.integrand
  fun_prop

lemma integrable_x {mu nu s : ℂ} (hs : 0<s.re) (p : ℝ×ℝ) :
    IntegrableOn (fun x => kernel mu nu s x p) (Ioi 0) := by
  have hr : IntegrableOn (fun x : ℝ => x^(s.re-1)*Real.exp (-(Real.cosh p.1+Real.cosh p.2)*x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := s.re-1) (p := 1) (by linarith) zero_lt_one (denominator_pos p)
  apply (hr.const_mul (Real.exp (mu.re*p.1+nu.re*p.2))).mono'
  · exact ((measurable mu nu s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm_kernel mu nu s hx p).le

lemma integral_norm_x {mu nu s : ℂ} (hs : 0<s.re) (p : ℝ×ℝ) :
    (∫x:ℝ in Ioi 0,‖kernel mu nu s x p‖)=
      ‖BesselKProductHyperbolic.kernel mu nu s p‖*Real.Gamma s.re := by
  calc
    _=Real.exp (mu.re*p.1+nu.re*p.2)*
        ∫x:ℝ in Ioi 0,x^(s.re-1)*Real.exp (-(Real.cosh p.1+Real.cosh p.2)*x) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => norm_kernel mu nu s hx p)
    _=_ := by
      rw [norm_hyperbolic]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs (denominator_pos p)
      simp only [neg_mul] at h ⊢
      rw [h,one_div,Real.inv_rpow (denominator_pos p).le,←Real.rpow_neg (denominator_pos p).le]
      ring

/-- Absolute convergence of the actual three-variable kernel, before applying Fubini. -/
theorem integrable {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    Integrable (Function.uncurry (kernel mu nu s))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hs : 0<s.re := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) h
  apply (integrable_prod_iff' (measurable mu nu s).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (integrable_x hs)
  · exact ((BesselKProductHyperbolic.integrable h).norm.mul_const (Real.Gamma s.re)).congr
      (Filter.Eventually.of_forall (fun p => (integral_norm_x hs p).symm))

lemma integral_x {mu nu s : ℂ} (hs : 0<s.re) (p : ℝ×ℝ) :
    (∫x:ℝ in Ioi 0,kernel mu nu s x p)=
      BesselKProductHyperbolic.kernel mu nu s p*Gamma s := by
  simp_rw [kernel_eq]
  rw [integral_const_mul]
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (denominator_pos p)
  simp only [neg_mul] at h ⊢
  rw [h,one_div,Complex.inv_cpow_ofReal_nonneg (denominator_pos p).le,←Complex.cpow_neg]
  simp only [BesselKProductHyperbolic.kernel,Complex.ofReal_add,mul_assoc]

lemma integral_plane (mu nu s : ℂ) (x : ℝ) :
    (∫p:ℝ×ℝ,kernel mu nu s x p)=4*((x:ℂ)^(s-1)*BesselK.K mu x*BesselK.K nu x) := by
  simp only [kernel,mul_assoc]
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul]
  rw [BesselK.K,BesselK.K]
  ring

end DirichletWeylBound.BesselKProductKernel
