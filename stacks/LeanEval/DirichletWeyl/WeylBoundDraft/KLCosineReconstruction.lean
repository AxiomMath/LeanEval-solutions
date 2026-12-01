module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialFourierMoment
public import Mathlib.Analysis.Fourier.Inversion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLCosineReconstruction
open Complex Set MeasureTheory Filter
open scoped FourierTransform

/-- The actual hyperbolic Laplace function in the K integral. -/
def laplace (x u : ℝ) : ℂ := (Real.exp (-x*Real.cosh u):ℂ)

lemma integrable_laplace {x : ℝ} (hx : 0<x) : Integrable (laplace x) := by
  have he : laplace x=BesselK.integrand 0 x := by
    funext u
    simp only [laplace,BesselK.integrand,zero_mul,add_zero,←Complex.ofReal_cosh,
      ←Complex.ofReal_mul,←Complex.ofReal_neg,Complex.ofReal_exp]
  rw [he]
  exact BesselK.integrable_integrand 0 hx

lemma continuous_laplace (x : ℝ) : Continuous (laplace x) := by unfold laplace;fun_prop

lemma fourier_laplace (x t : ℝ) : 𝓕 (laplace x) t=2*BesselK.K (I*(2*Real.pi*t:ℝ)) x := by
  rw [Real.fourier_eq']
  calc
    _ = ∫u : ℝ,BesselK.integrand (-(I*(2*Real.pi*t:ℝ))) x u := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      simp only [laplace,BesselK.integrand,RCLike.inner_apply,conj_trivial,smul_eq_mul,
        Complex.ofReal_exp,Complex.ofReal_mul,←Complex.exp_add,←Complex.ofReal_cosh]
      congr 1
      push_cast
      ring
    _ = 2*BesselK.K (-(I*(2*Real.pi*t:ℝ))) x := by unfold BesselK.K;ring
    _ = _ := by rw [BesselK.K_neg_order]

/-- The already proved fixed-angle contour shift makes the full spectral K integral absolutely convergent. -/
lemma integrable_order {x : ℝ} (hx : 0<x) : Integrable (fun t : ℝ => BesselK.K (I*(t:ℂ)) x) := by
  have hθ : 0<Real.pi/4 := by positivity
  have hi := (ExponentialFourierMoment.integrable_exp_abs hθ).mul_const
    (BesselKOrderDecay.zeroOrder (x*Real.cos (Real.pi/4)))
  apply hi.mono' (((BesselK.differentiable_K_order hx).continuous.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  exact Eventually.of_forall (fun t => BesselKOrderDecay.norm_K_le_shift t hx hθ.le (by linarith [Real.pi_pos]))

lemma integrable_fourier {x : ℝ} (hx : 0<x) : Integrable (𝓕 (laplace x)) := by
  have hk := (integrable_comp_mul_left_iff (fun t : ℝ => BesselK.K (I*(t:ℂ)) x)
    (by positivity : (2*Real.pi:ℝ)≠0)).mpr (integrable_order hx)
  change Integrable (fun t : ℝ => 𝓕 (laplace x) t)
  simpa only [fourier_laplace] using hk.const_mul (2:ℂ)

lemma integrable_phase {x : ℝ} (hx : 0<x) (a : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x) := by
  apply (integrable_order hx).norm.mono' (by
    exact ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (I*(a:ℂ)*(t:ℂ)))).mul
      ((BesselK.differentiable_K_order hx).continuous.comp (by fun_prop))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp [Complex.norm_exp]

/-- Ordinary Fourier inversion, with the true 2*pi change of variables made explicit. -/
theorem exponential_integral {x : ℝ} (hx : 0<x) (a : ℝ) :
    (1/(Real.pi:ℂ))*(∫t : ℝ,Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x)=laplace x a := by
  have h := (integrable_laplace hx).fourierInv_fourier_eq (integrable_fourier hx) (continuous_laplace x).continuousAt (v:=a)
  rw [Real.fourierInv_eq'] at h
  simp_rw [fourier_laplace] at h
  let f : ℝ→ℂ := fun t => Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x
  have he : (∫t : ℝ,Complex.exp (((2*Real.pi*inner ℝ t a:ℝ):ℂ)*I)* (2*BesselK.K (I*(2*Real.pi*t:ℝ)) x))=
      2*(∫t : ℝ,f (2*Real.pi*t)) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp [f]
    have hp : ((2*Real.pi*inner ℝ t a:ℝ):ℂ)*I=I*(a:ℂ)*(2*Real.pi*t:ℝ) := by
      change ((2*Real.pi*(a*t):ℝ):ℂ)*I=_
      push_cast
      ring
    simp only [RCLike.inner_apply,conj_trivial] at hp ⊢
    rw [hp]
    ring
  simp only [smul_eq_mul] at h
  rw [he,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ)<2*Real.pi)),Complex.real_smul] at h
  convert h using 1
  push_cast
  dsimp [f]
  field_simp

lemma integrable_cosine {x : ℝ} (hx : 0<x) (a : ℝ) :
    Integrable (fun t : ℝ => (Real.cos (a*t):ℂ)*BesselK.K (I*(t:ℂ)) x) := by
  apply (integrable_order hx).norm.mono' (by
    exact ((by fun_prop : Continuous (fun t : ℝ => (Real.cos (a*t):ℂ))).mul
      ((BesselK.differentiable_K_order hx).continuous.comp (by fun_prop))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

lemma cosine_integral {x : ℝ} (hx : 0<x) (a : ℝ) :
    (1/(Real.pi:ℂ))*(∫t : ℝ,(Real.cos (a*t):ℂ)*BesselK.K (I*(t:ℂ)) x)=laplace x a := by
  have h := congrArg (fun z : ℂ => (z.re:ℂ)) (exponential_integral hx a)
  have he : (fun t : ℝ => ((Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x).re:ℂ))=
      fun t : ℝ => (Real.cos (a*t):ℂ)*BesselK.K (I*(t:ℂ)) x := by
    funext t
    apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,BesselK.K_imaginary_order_im]
  have hr := integral_re (integrable_phase hx a)
  change (∫t : ℝ,(Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x).re)=
    (∫t : ℝ,Complex.exp (I*(a:ℂ)*(t:ℂ))*BesselK.K (I*(t:ℂ)) x).re at hr
  have hc : (1/(Real.pi:ℂ))=Complex.ofReal (1/Real.pi) := by push_cast;rfl
  simp only [hc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,laplace,Complex.ofReal_mul] at h
  rw [←hr,←integral_complex_ofReal,he] at h
  simpa only [laplace,Complex.ofReal_div,Complex.ofReal_one] using h

/-- Genuine positive-axis cosine inversion of the K kernel at every real spatial Fourier point. -/
theorem cosine_Ioi {x : ℝ} (hx : 0<x) (a : ℝ) :
    (2/(Real.pi:ℂ))*(∫t : ℝ in Ioi 0,(Real.cos (a*t):ℂ)*BesselK.K (I*(t:ℂ)) x)=laplace x a := by
  let f : ℝ→ℂ := fun t => (Real.cos (a*t):ℂ)*BesselK.K (I*(t:ℂ)) x
  have hf := integrable_cosine hx a
  have he (t : ℝ) : f (-t)=f t := by simp [f,Complex.ofReal_neg,mul_neg,BesselK.K_neg_order]
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at hn
  simp_rw [he] at hn
  have hs := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf
  change (∫t : ℝ in Ioi 0,f t)+(∫t : ℝ in (Ioi 0)ᶜ,f t)=(∫t : ℝ,f t) at hs
  rw [compl_Ioi,←hn] at hs
  have h := cosine_integral hx a
  change (1/(Real.pi:ℂ))*(∫t : ℝ,f t)=_ at h
  rw [←hs] at h
  exact (show (2/(Real.pi:ℂ))*(∫t : ℝ in Ioi 0,f t)=
    (1/(Real.pi:ℂ))*((∫t : ℝ in Ioi 0,f t)+(∫t : ℝ in Ioi 0,f t)) by ring).trans h

end DirichletWeylBound.KLCosineReconstruction
