module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianCosineIntegration
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSpectralComplex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianAbelCosh
open Complex MeasureTheory Set Filter
open scoped Topology

lemma complex_integral (f : ℝ → ℝ) :
    (∫x : ℝ in Ioi 0, (f x:ℂ))=((∫x : ℝ in Ioi 0,f x : ℝ):ℂ) := by
  simpa only [Complex.ofRealLI_apply] using
    Complex.ofRealLI.integral_comp_comm (μ := volume.restrict (Ioi 0)) f

/-- The actual Gaussian/Abel/cosine integrand; both variables are integrated over positive reals. -/
def joint (p η t x u : ℝ) : ℂ :=
  ((Real.exp (-p*x^2)*Real.exp (-η*Real.cosh u)*Real.cos (x*Real.cosh u)*Real.cos (2*t*u):ℝ):ℂ)

/-- Integrating the ordinary Gaussian leaves this genuine cosh-square kernel. -/
def angular (p η t u : ℝ) : ℂ :=
  ((Real.exp (-η*Real.cosh u)*Real.exp (-(Real.cosh u)^2/(4*p))*Real.cos (2*t*u):ℝ):ℂ)

lemma integrable_cosh_exp {η : ℝ} (hη : 0<η) :
    Integrable (fun u : ℝ => Real.exp (-η*Real.cosh u)) := by
  have h := (BesselK.integrable_integrand 0 hη).norm
  simpa only [BesselK.norm_integrand,Complex.zero_re,zero_mul,add_zero] using h

lemma norm_joint_le (p η t x u : ℝ) :
    ‖joint p η t x u‖≤Real.exp (-p*x^2)*Real.exp (-η*Real.cosh u) := by
  simp only [joint,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (abs_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))

/-- This Fubini step uses two actual positive integrable majorants at every positive Abel damping. -/
theorem integrable_joint {p η : ℝ} (hp : 0<p) (hη : 0<η) (t : ℝ) :
    Integrable (Function.uncurry (joint p η t))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply ((integrable_exp_neg_mul_sq hp).integrableOn.mul_prod
    (integrable_cosh_exp hη).integrableOn).mono' (by unfold joint Function.uncurry; fun_prop)
  exact ae_of_all _ (fun z => norm_joint_le p η t z.1 z.2)

lemma integral_joint_u (p η t x : ℝ) :
    (∫u : ℝ in Ioi 0, joint p η t x u)=
      (Real.exp (-p*x^2):ℂ)*BesselSpectralComplex.regularizedCosh η x t := by
  rw [BesselSpectralComplex.regularizedCosh,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [joint,Complex.ofReal_mul]
  ring

lemma integral_joint_x {p : ℝ} (hp : 0<p) (η t u : ℝ) :
    (∫x : ℝ in Ioi 0, joint p η t x u)=
      (Real.sqrt (Real.pi/p)/2:ℝ)*angular p η t u := by
  have he (x : ℝ) : joint p η t x u=
      ((Real.exp (-p*x^2)*Real.cos (Real.cosh u*x):ℝ):ℂ)*
        ((Real.exp (-η*Real.cosh u)*Real.cos (2*t*u):ℝ):ℂ) := by
    simp only [joint,Complex.ofReal_mul]
    rw [mul_comm (Real.cosh u) x]
    ring
  simp_rw [he]
  rw [integral_mul_const,complex_integral,GaussianCosineIntegration.integral_cosine_Ioi hp]
  simp only [angular,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

/-- Exact Gaussian transform of the regularized cosh integral, justified by absolute Fubini. -/
theorem gaussian_transform {p η : ℝ} (hp : 0<p) (hη : 0<η) (t : ℝ) :
    (∫x : ℝ in Ioi 0, (Real.exp (-p*x^2):ℂ)*BesselSpectralComplex.regularizedCosh η x t)=
      (Real.sqrt (Real.pi/p)/2:ℝ)*∫u : ℝ in Ioi 0, angular p η t u := by
  have h := integral_integral_swap (integrable_joint hp hη t)
  simp_rw [integral_joint_u,integral_joint_x hp] at h
  simpa only [integral_const_mul] using h

lemma cosh_square_identity {p : ℝ} (hp : 0<p) (u : ℝ) :
    -(Real.cosh u)^2/(4*p)=-(1/(8*p))-(1/(8*p))*Real.cosh (2*u) := by
  rw [Real.cosh_two_mul]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq u]

lemma norm_angular_le {p η : ℝ} (hp : 0<p) (hη : 0≤η) (t u : ℝ) :
    ‖angular p η t u‖≤Real.exp (-(1/(4*p))*Real.cosh u) := by
  have hc := Real.one_le_cosh u
  have he : Real.exp (-η*Real.cosh u)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (Real.cosh_pos u).le)
  have hs : Real.exp (-(Real.cosh u)^2/(4*p))≤Real.exp (-(1/(4*p))*Real.cosh u) := by
    apply Real.exp_le_exp.mpr
    have h : Real.cosh u≤(Real.cosh u)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left h (show 0≤1/(4*p) by positivity)
    convert neg_le_neg hh using 1 <;> first | rfl | ring
  simp only [angular,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1*Real.exp (-(Real.cosh u)^2/(4*p))*1 := by
      gcongr
      exact Real.abs_cos_le_one _
    _ ≤ _ := by simpa using hs

/-- Uniform Gaussian-cosh domination removes the Abel damping after Gaussian transformation. -/
theorem tendsto_angular_integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    Tendsto (fun η : ℝ => ∫u : ℝ in Ioi 0, angular p η t u) (𝓝[>] 0)
      (𝓝 (∫u : ℝ in Ioi 0, angular p 0 t u)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (-(1/(4*p))*Real.cosh u))
  · exact Eventually.of_forall (fun η => (show Continuous (angular p η t) by unfold angular; fun_prop).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ae_of_all _ (norm_angular_le hp hη.le t)
  · exact (integrable_cosh_exp (show 0<1/(4*p) by positivity)).integrableOn
  · exact ae_of_all _ (fun u => (show ContinuousAt (fun η : ℝ => angular p η t u) 0 by
      unfold angular; fun_prop).tendsto.mono_left nhdsWithin_le_nhds)

/-- The undamped Gaussian-cosh integral is the original K at half the cosine frequency. -/
theorem angular_zero {p : ℝ} (hp : 0<p) (t : ℝ) :
    (∫u : ℝ in Ioi 0, angular p 0 t u)=
      (Real.exp (-(1/(8*p)))/2:ℝ)*BesselK.K (I*(t:ℂ)) (1/(8*p)) := by
  have he (u : ℝ) : angular p 0 t u=
      (Real.exp (-(1/(8*p))):ℂ)*
        ((Real.exp (-(1/(8*p))*Real.cosh (2*u))*Real.cos (t*(2*u)):ℝ):ℂ) := by
    simp only [angular,zero_mul,neg_zero,Real.exp_zero,one_mul,cosh_square_identity hp,
      sub_eq_add_neg,Real.exp_add,neg_mul,Complex.ofReal_mul]
    rw [show 2*t*u=t*(2*u) by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul,complex_integral,
    integral_comp_mul_left_Ioi (fun v : ℝ => Real.exp (-(1/(8*p))*Real.cosh v)*Real.cos (t*v)) 0
      (show 0<(2:ℝ) by norm_num)]
  rw [BesselK.K_imaginary_order_cosine_Ioi t (show 0<1/(8*p) by positivity)]
  norm_num only [mul_zero,smul_eq_mul]
  push_cast
  ring

end DirichletWeylBound.GaussianAbelCosh
