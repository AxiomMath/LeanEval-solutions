module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianKIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianSinhLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianAbelCosh
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhRegularized

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianBesselK
open Complex Real MeasureTheory Set Filter
open scoped Topology

def joint (p θ t x u : ℝ) : ℂ :=
  ((Real.exp (-p*x^2)*BesselSinhRegularized.kernel θ x (2*t) u:ℝ):ℂ)

lemma integrable_joint {p θ : ℝ} (hp : 0<p) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) (t : ℝ) :
    Integrable (Function.uncurry (joint p θ t))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (GaussianKIntegrability.joint hp (BesselKOrderDecay.cos_pos hθ hθ')).mono'
  · unfold joint Function.uncurry BesselSinhRegularized.kernel
    fun_prop
  · apply ae_of_all
    intro z
    simp only [Function.uncurry,joint,BesselSinhRegularized.kernel,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hc := mul_le_of_le_one_right (Real.exp_pos (-z.1*Real.cos θ*Real.cosh z.2)).le
      (Real.abs_cos_le_one (z.1*Real.sin θ*Real.sinh z.2))
    have hh := (mul_le_mul_of_nonneg_right hc (abs_nonneg (Real.cos (2*t*z.2)))).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    convert mul_le_mul_of_nonneg_left hh (Real.exp_pos (-p*z.1^2)).le using 1 <;> first | rfl | ring_nf

lemma integral_u (p θ t x : ℝ) :
    (∫u : ℝ in Ioi 0,joint p θ t x u)=
      (Real.exp (-p*x^2):ℂ)*BesselSinhRegularized.regularized θ x (2*t) := by
  simp only [joint,Complex.ofReal_mul,BesselSinhRegularized.regularized,integral_const_mul]

lemma integral_x (p θ t u : ℝ) :
    (∫x : ℝ in Ioi 0,joint p θ t x u)=(GaussianSinhLimit.angular p θ t u:ℂ) := by
  have he (x : ℝ) : joint p θ t x u=
      ((GaussianLaplaceCosine.amplitude p (Real.cos θ*Real.cosh u) x*
        Real.cos ((Real.sin θ*Real.sinh u)*x):ℝ):ℂ)*(Real.cos (2*t*u):ℂ) := by
    unfold joint
    rw [←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    unfold BesselSinhRegularized.kernel GaussianLaplaceCosine.amplitude
    rw [show -p*x^2-(Real.cos θ*Real.cosh u)*x=-p*x^2+(-x*Real.cos θ*Real.cosh u) by ring,Real.exp_add,
      show (Real.sin θ*Real.sinh u)*x=x*Real.sin θ*Real.sinh u by ring]
    ring
  simp_rw [he]
  rw [integral_mul_const,GaussianAbelCosh.complex_integral]
  simp only [GaussianSinhLimit.angular,GaussianLaplaceCosine.value,Complex.ofReal_mul]

/-- Exact Gaussian transform of the genuinely rotated scalar K integral. -/
lemma gaussian_rotated {p θ : ℝ} (hp : 0<p) (hθ : 0≤θ) (hθ' : θ<Real.pi/2) (t : ℝ) :
    (Real.cosh (2*t*θ):ℂ)*(∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x)=
      ((∫u : ℝ in Ioi 0,GaussianSinhLimit.angular p θ t u:ℝ):ℂ) := by
  have h := integral_integral_swap (integrable_joint hp hθ hθ' t)
  simp_rw [integral_u,integral_x] at h
  rw [GaussianAbelCosh.complex_integral] at h
  rw [←h,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [BesselSinhRegularized.regularized_eq (2*t) hx hθ hθ']
  ring

lemma boundary_integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    ((∫u : ℝ in Ioi 0,GaussianSinhLimit.boundary p t u:ℝ):ℂ)=
      ((Real.sqrt (Real.pi/p)/4*Real.exp (1/(8*p)):ℝ):ℂ)*BesselK.K (I*(t:ℂ)) (1/(8*p)) := by
  rw [←GaussianAbelCosh.complex_integral]
  have he (u : ℝ) : (GaussianSinhLimit.boundary p t u:ℂ)=
      ((Real.sqrt (Real.pi/p)/2*Real.exp (1/(4*p)):ℝ):ℂ)*GaussianAbelCosh.angular p 0 t u := by
    have hs : -(Real.sinh u)^2/(4*p)=1/(4*p)+(-(Real.cosh u)^2/(4*p)) := by
      have hh := Real.cosh_sq_sub_sinh_sq u
      field_simp
      nlinarith
    simp only [GaussianSinhLimit.boundary,GaussianAbelCosh.angular,zero_mul,neg_zero,
      Real.exp_zero,one_mul,hs,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_div]
    ring
  simp_rw [he,integral_const_mul]
  rw [GaussianAbelCosh.angular_zero hp t]
  have hex : Real.exp (1/(4*p))*Real.exp (-(1/(8*p)))=Real.exp (1/(8*p)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  push_cast
  calc
    _=((Real.sqrt (Real.pi/p)/4:ℝ):ℂ)*
      ((Real.exp (1/(4*p))*Real.exp (-(1/(8*p))):ℝ):ℂ)*BesselK.K (I*(t:ℂ)) (1/(8*p)) := by push_cast;ring
    _=_ := by rw [hex];push_cast;ring

/-- Classical Gaussian K transform, derived from the true rotation-Abel integral and dominated
convergence after Gaussian integration. The cosh denominator is essential. -/
theorem integral {p : ℝ} (hp : 0<p) (t : ℝ) :
    (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x)=
      ((Real.sqrt (Real.pi/p)*Real.exp (1/(8*p))/(4*Real.cosh (Real.pi*t)):ℝ):ℂ)*
        BesselK.K (I*(t:ℂ)) (1/(8*p)) := by
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp (GaussianSinhLimit.tendsto_integral hp t)
  have hleft : Tendsto (fun θ : ℝ => (Real.cosh (2*t*θ):ℂ)*
      (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x))
      (𝓝[<] (Real.pi/2)) (𝓝 ((Real.cosh (Real.pi*t):ℂ)*
      (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x))) := by
    have hc : Continuous (fun θ : ℝ => (Real.cosh (2*t*θ):ℂ)*
      (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x)) := by fun_prop
    convert (hc.tendsto (Real.pi/2)).mono_left nhdsWithin_le_nhds using 1 <;> congr 3 <;> ring
  have he : (fun θ : ℝ => (Real.cosh (2*t*θ):ℂ)*
      (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x)) =ᶠ[𝓝[<] (Real.pi/2)]
      (fun θ : ℝ => ((∫u : ℝ in Ioi 0,GaussianSinhLimit.angular p θ t u:ℝ):ℂ)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by positivity : (0:ℝ)<Real.pi/2)).filter_mono nhdsWithin_le_nhds] with θ hθ hθ0
    exact gaussian_rotated hp hθ0.le hθ t
  have hh := tendsto_nhds_unique (hleft.congr' he) hlim
  rw [boundary_integral hp t] at hh
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  apply mul_left_cancel₀ hc
  rw [hh]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp

end DirichletWeylBound.GaussianBesselK
