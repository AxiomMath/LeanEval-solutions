module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactKLSpectralProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianBesselDifference

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactKLGaussianSpectral
open Complex MeasureTheory Set PositiveWeightedL2Core CompactKLSpectralProduct
open scoped ComplexConjugate

lemma measurable_bessel : Measurable (fun p : ℝ×ℝ => BesselJ.J (I*(2*p.2:ℝ)) p.1) := by
  have hi : Measurable (fun p : (ℝ×ℝ)×ℝ => BesselJ.integrand (I*(2*p.1.2:ℝ)) p.1.1 p.2) := by
    unfold BesselJ.integrand BesselJ.weight
    fun_prop
  have hm := hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (-1:ℝ) 1))
  have hg : Continuous (fun p : ℝ×ℝ => Complex.Gamma (I*(2*p.2:ℝ)+1/2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hG : ContinuousAt Complex.Gamma (I*(2*p.2:ℝ)+1/2) := by
      apply Complex.continuousAt_Gamma
      intro n hn
      have h := congrArg Complex.re hn
      simp at h
      have hN := Nat.cast_nonneg (α := ℝ) n
      linarith
    exact hG.comp (f := fun q : ℝ×ℝ => I*(2*q.2:ℝ)+1/2) (by fun_prop)
  have hn : Measurable (fun p : ℝ×ℝ => ((p.1/2:ℝ):ℂ)^(I*(2*p.2:ℝ))/
      ((Real.sqrt Real.pi:ℂ)*Complex.Gamma (I*(2*p.2:ℝ)+1/2))) := by
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => ((p.1/2:ℝ):ℂ)^(I*(2*p.2:ℝ)))).div
      (measurable_const.mul hg.measurable)
  exact hn.mul hm.measurable

/-- The half-line opposite-order expression dictated by evenness of the two actual K transforms. -/
def halfKernel (f g : core) (x t : ℝ) : ℂ :=
  (t:ℂ)*(BesselJ.J (I*(2*t:ℝ)) x-BesselJ.J (-(I*(2*t:ℝ))) x)*forward f t*conj (forward g t)

lemma halfKernel_eq (f g : core) (x t : ℝ) :
    halfKernel f g x t=kernel f g x t+kernel f g x (-t) := by
  simp only [halfKernel,kernel,forward_even,Complex.ofReal_neg]
  have he : I*((2*(-t):ℝ):ℂ)=-(I*((2*t:ℝ):ℂ)) := by push_cast; ring
  rw [he]
  ring

lemma integrable_half (f g : core) {x : ℝ} (hx : 0<x) : Integrable (halfKernel f g x) := by
  have h := (integrable_kernel f g hx).add (integrable_kernel f g hx).comp_neg
  have he : halfKernel f g x=(fun t => kernel f g x t+kernel f g x (-t)) := funext (halfKernel_eq f g x)
  rw [he]
  exact h

/-- Exact full-to-half-line conversion; there is no erroneous extra factor two. -/
theorem full_eq_half (f g : core) {x : ℝ} (hx : 0<x) :
    (∫t : ℝ, kernel f g x t)=∫t : ℝ in Ioi 0, halfKernel f g x t := by
  have hi := integrable_kernel f g hx
  have hn := integral_comp_neg_Ioi 0 (kernel f g x)
  simp only [neg_zero] at hn
  have h := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn,←integral_add hi.integrableOn hi.comp_neg.integrableOn] at h
  simpa only [←halfKernel_eq] using h.symm

lemma norm_half_le (f g : core) {x : ℝ} (hx : 0<x) (t : ℝ) :
    ‖halfKernel f g x t‖≤(2*Real.sqrt 2)*(|t| *Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖) := by
  have hp := BesselJ.norm_J_two_imaginary_div_cosh_le t hx
  have hm := BesselJ.norm_J_two_imaginary_div_cosh_le (-t) hx
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)] at hp hm
  have hp' := (div_le_iff₀ (Real.cosh_pos (Real.pi*t))).mp hp
  have hm' := (div_le_iff₀ (Real.cosh_pos (Real.pi*(-t)))).mp hm
  simp only [mul_neg,Complex.ofReal_neg,Real.cosh_neg] at hm'
  have hd := (norm_sub_le (BesselJ.J (I*(2*t:ℝ)) x) (BesselJ.J (-(I*(2*t:ℝ))) x)).trans
    (add_le_add hp' hm')
  simp only [halfKernel,norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |t| *(Real.sqrt 2*Real.cosh (Real.pi*t)+Real.sqrt 2*Real.cosh (Real.pi*t))*‖forward f t‖*‖forward g t‖ := by gcongr
    _ = _ := by ring

lemma measurable_half (f g : core) : Measurable (Function.uncurry (halfKernel f g)) := by
  have hm := measurable_bessel.comp (f := fun p : ℝ×ℝ => (p.1,-p.2)) (by fun_prop)
  simp only [Function.comp_def,mul_neg,Complex.ofReal_neg] at hm
  unfold Function.uncurry halfKernel
  exact ((Complex.measurable_ofReal.comp measurable_snd).mul (measurable_bessel.sub hm)).mul
    ((continuous_forward f).measurable.comp measurable_snd) |>.mul
      (Complex.continuous_conj.measurable.comp ((continuous_forward g).measurable.comp measurable_snd))

/-- Absolute mixed Gaussian/spectral integrability follows from genuine KL square integrability. -/
theorem integrable_joint (f g : core) {p : ℝ} (hp : 0<p) :
    Integrable (fun z : ℝ×ℝ => (Real.exp (-p*z.1^2):ℂ)*halfKernel f g z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hi := (((integrable_exp_neg_mul_sq hp).integrableOn (s := Ioi (0:ℝ))).mul_prod
    ((integrable_product f g).integrableOn (s := Ioi (0:ℝ)))).const_mul (2*Real.sqrt 2)
  apply hi.mono' (((by fun_prop : Measurable (fun z : ℝ×ℝ => (Real.exp (-p*z.1^2):ℂ))).mul
    (measurable_half f g)).aestronglyMeasurable)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  dsimp only [Pi.mul_apply,Function.uncurry]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (norm_half_le f g hz.1 z.2)
    (Real.exp_pos (-p*z.1^2)).le) ?_
  ring

/-- Evaluation of one Gaussian argument fiber using the actual opposite-order J identity. -/
lemma integral_argument (f g : core) {p : ℝ} (hp : 0<p) (t : ℝ) :
    (∫x : ℝ in Ioi 0, (Real.exp (-p*x^2):ℂ)*halfKernel f g x t)=
      (-(I/(Real.pi:ℂ))*(Real.sqrt (Real.pi/p):ℂ)*(Real.exp (-(1/(8*p))):ℂ))*
        ((t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*(t:ℂ)) (1/(8*p))*forward f t*conj (forward g t)) := by
  have he (x : ℝ) : (Real.exp (-p*x^2):ℂ)*halfKernel f g x t=
      GaussianBesselDifference.integrand p t x*((t:ℂ)*forward f t*conj (forward g t)) := by
    unfold halfKernel GaussianBesselDifference.integrand
    ring
  simp_rw [he]
  rw [integral_mul_const,GaussianBesselDifference.integral hp]
  ring

/-- The Gaussian transform of the actual full-line compact KL/J expression is the tested
Macdonald spectral kernel, with every constant retained. -/
theorem gaussian_transform (f g : core) {p : ℝ} (hp : 0<p) :
    (∫x : ℝ in Ioi 0, (Real.exp (-p*x^2):ℂ)*(∫t : ℝ,kernel f g x t))=
      (-(I/(Real.pi:ℂ))*(Real.sqrt (Real.pi/p):ℂ)*(Real.exp (-(1/(8*p))):ℂ))*
        ∫t : ℝ in Ioi 0,(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*(t:ℂ)) (1/(8*p))*
          forward f t*conj (forward g t) := by
  calc
    _=∫x : ℝ in Ioi 0,∫t : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*halfKernel f g x t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [full_eq_half f g hx,integral_const_mul]
    _=∫t : ℝ in Ioi 0,∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*halfKernel f g x t :=
      integral_integral_swap (integrable_joint f g hp)
    _=_ := by simp_rw [integral_argument f g hp]; rw [integral_const_mul]

end DirichletWeylBound.CompactKLGaussianSpectral
