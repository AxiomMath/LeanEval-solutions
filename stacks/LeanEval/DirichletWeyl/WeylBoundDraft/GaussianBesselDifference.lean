module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianAbelCosh
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortBesselAbel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianBesselDifference
open Complex MeasureTheory Set Filter
open scoped Topology

/-- The actual opposite-order Bessel difference, with Gaussian damping in its argument. -/
def integrand (p t x : ℝ) : ℂ := (Real.exp (-p*x^2):ℂ)*
  (BesselJ.J (I*(2*t:ℝ)) x-BesselJ.J (-(I*(2*t:ℝ))) x)

lemma integrable_bessel {p : ℝ} (hp : 0<p) (t : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*BesselJ.J (I*(t:ℂ)) x) (Ioi 0) := by
  apply ((integrable_exp_neg_mul_sq hp).integrableOn.mul_const
    (Real.sqrt (Real.cosh (Real.pi*t)))).mono'
  · exact ((show Continuous (fun x : ℝ => (Real.exp (-p*x^2):ℂ)) by fun_prop).continuousOn.mul
      (BesselJ.continuousOn_J (by simp))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (BesselJ.norm_J_imaginary_le t hx) (Real.exp_pos _).le

/-- Absolute convergence holds before the Gaussian difference is evaluated. -/
theorem integrable {p : ℝ} (hp : 0<p) (t : ℝ) : IntegrableOn (integrand p t) (Ioi 0) := by
  have h := (integrable_bessel hp (2*t)).sub (integrable_bessel hp (-(2*t)))
  change IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*BesselJ.J (I*((2*t:ℝ):ℂ)) x-
    (Real.exp (-p*x^2):ℂ)*BesselJ.J (I*((-(2*t):ℝ):ℂ)) x) (Ioi 0) at h
  change IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*
    (BesselJ.J (I*(2*t:ℝ)) x-BesselJ.J (-(I*(2*t:ℝ))) x)) (Ioi 0)
  simpa only [Pi.sub_apply,Complex.ofReal_neg,mul_neg,mul_sub] using h

lemma integrable_regularized {p η : ℝ} (hp : 0<p) (hη : 0<η) (t : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ))) (Ioi 0) := by
  have h := (GaussianAbelCosh.integrable_joint hp hη t).integral_prod_left
  simp only [Function.uncurry,GaussianAbelCosh.integral_joint_u] at h
  simpa only [IntegrableOn,mul_assoc] using h.mul_const (Real.tanh (Real.pi*t):ℂ)

/-- Dominated convergence transfers the genuine Abel-cosh boundary to its Gaussian integral. -/
theorem tendsto_regularized_integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    Tendsto (fun η : ℝ => ∫x : ℝ in Ioi 0, (Real.exp (-p*x^2):ℂ)*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ))) (𝓝[>] 0)
      (𝓝 (-((Real.pi:ℂ)/(4*I*(Real.cosh (Real.pi*t):ℂ)))*(∫x : ℝ in Ioi 0,integrand p t x))) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0:ℝ))
    (F := fun η x : ℝ => (Real.exp (-p*x^2):ℂ)*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ)))
    (f := fun x : ℝ => (Real.exp (-p*x^2):ℂ)*
      ((Real.pi:ℂ)/(4*I*(Real.cosh (Real.pi*t):ℂ))*
        (BesselJ.J (-(I*(2*t:ℝ))) x-BesselJ.J (I*(2*t:ℝ)) x)))
    (μ := volume.restrict (Ioi 0))
    (fun x : ℝ => (2*Real.pi)*(Real.exp (-p*x^2)*Real.exp (1+|x|)))
  have hm : ∀ᶠ η : ℝ in 𝓝[>] 0, AEStronglyMeasurable (fun x : ℝ =>
      (Real.exp (-p*x^2):ℂ)*(BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ)))
      (volume.restrict (Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (integrable_regularized hp hη t).aestronglyMeasurable
  have hb : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0),
      ‖(Real.exp (-p*x^2):ℂ)*(BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ))‖≤
        (2*Real.pi)*(Real.exp (-p*x^2)*Real.exp (1+|x|)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with η hη
    apply ae_of_all
    intro x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    convert mul_le_mul_of_nonneg_left
      (ShortBesselAbel.norm_regularized_tanh_le ⟨hη.1,hη.2.le⟩ x t) (Real.exp_pos (-p*x^2)).le using 1 <;> first | rfl | ring
  have hl : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), Tendsto (fun η : ℝ =>
      (Real.exp (-p*x^2):ℂ)*(BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ)))
      (𝓝[>] 0) (𝓝 ((Real.exp (-p*x^2):ℂ)*
        ((Real.pi:ℂ)/(4*I*(Real.cosh (Real.pi*t):ℂ))*
          (BesselJ.J (-(I*(2*t:ℝ))) x-BesselJ.J (I*(2*t:ℝ)) x)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (BesselSpectralComplex.tendsto_regularizedCosh_tanh t hx).const_mul _
  have hh := h hm hb ((GaussianCosineIntegration.integrable_exp_bound hp).const_mul (2*Real.pi)).integrableOn hl
  convert hh using 2
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  unfold integrand
  ring

/-- The Gaussian transform of the opposite-order J difference follows from the actual Abel
boundary and the actual K integral. This includes t=0 and introduces no J-series premise. -/
theorem integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    (∫x : ℝ in Ioi 0, integrand p t x)=
      -(I/(Real.pi:ℂ))*(Real.sqrt (Real.pi/p):ℂ)*(Real.sinh (Real.pi*t):ℂ)*
        (Real.exp (-(1/(8*p))):ℂ)*BesselK.K (I*(t:ℂ)) (1/(8*p)) := by
  have ht := ((GaussianAbelCosh.tendsto_angular_integral hp t).const_mul
    ((Real.sqrt (Real.pi/p)/2:ℝ):ℂ)).mul_const (Real.tanh (Real.pi*t):ℂ)
  rw [GaussianAbelCosh.angular_zero hp] at ht
  have he : (fun η : ℝ => ∫x : ℝ in Ioi 0, (Real.exp (-p*x^2):ℂ)*
      (BesselSpectralComplex.regularizedCosh η x t*(Real.tanh (Real.pi*t):ℂ))) =ᶠ[𝓝[>] 0]
      (fun η : ℝ => (((Real.sqrt (Real.pi/p)/2:ℝ):ℂ)*
        ∫u : ℝ in Ioi 0,GaussianAbelCosh.angular p η t u)*(Real.tanh (Real.pi*t):ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    simp_rw [←mul_assoc]
    rw [integral_mul_const,GaussianAbelCosh.gaussian_transform hp hη]
  have hh := tendsto_nhds_unique (tendsto_regularized_integral hp t) (ht.congr' he.symm)
  have hpi := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  rw [Real.tanh_eq_sinh_div_cosh] at hh
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat] at hh
  field_simp [hpi,hc] at hh ⊢
  linear_combination -hh/4

end DirichletWeylBound.GaussianBesselDifference
