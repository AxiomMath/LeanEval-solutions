module
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianCosineIntegration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianLaplaceCosine
open Real MeasureTheory Set Filter
open scoped Topology

def amplitude (p a x : ℝ) : ℝ := Real.exp (-p*x^2-a*x)
def slope (p a x : ℝ) : ℝ := (-2*p*x-a)*amplitude p a x
def value (p a b : ℝ) : ℝ := ∫x : ℝ in Ioi 0,amplitude p a x*Real.cos (b*x)

lemma amplitude_pos (p a x : ℝ) : 0<amplitude p a x := Real.exp_pos _
lemma amplitude_le {a x : ℝ} (ha : 0≤a) (hx : 0≤x) (p : ℝ) :
    amplitude p a x≤Real.exp (-p*x^2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha hx]
lemma hasDerivAt_amplitude (p a x : ℝ) : HasDerivAt (amplitude p a) (slope p a x) x := by
  change HasDerivAt (fun y : ℝ => Real.exp (-p*y^2-a*y)) ((-2*p*x-a)*Real.exp (-p*x^2-a*x)) x
  convert ((((hasDerivAt_id x).pow 2).const_mul (-p)).sub ((hasDerivAt_id x).const_mul a)).exp using 1 <;>
    simp [amplitude,slope,Pi.pow_apply,Pi.sub_apply,mul_comm,mul_left_comm,mul_assoc] <;> ring
lemma slope_nonpos {p a x : ℝ} (hp : 0<p) (ha : 0≤a) (hx : 0≤x) : slope p a x≤0 := by
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (amplitude_pos p a x).le
lemma tendsto_amplitude {p a : ℝ} (hp : 0<p) (ha : 0≤a) :
    Tendsto (amplitude p a) atTop (𝓝 0) := by
  have hg := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hp 0).mono_left atTop_le_cocompact
  simp only [Real.rpow_zero,one_mul] at hg
  exact squeeze_zero' (Eventually.of_forall fun x => (amplitude_pos p a x).le)
    ((eventually_ge_atTop 0).mono fun x hx => amplitude_le ha hx p) hg
lemma integrable_amplitude {p a : ℝ} (hp : 0<p) (ha : 0≤a) :
    IntegrableOn (amplitude p a) (Ioi 0) := by
  apply (integrable_exp_neg_mul_sq hp).integrableOn.mono' (by unfold amplitude;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (amplitude_pos p a x)]
  exact amplitude_le ha hx.le p
lemma integrable_slope {p a : ℝ} (hp : 0<p) (ha : 0≤a) : IntegrableOn (slope p a) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hasDerivAt_amplitude p a x)
    (fun x hx => slope_nonpos hp ha hx.le) (tendsto_amplitude hp ha)
lemma integral_neg_slope {p a : ℝ} (hp : 0<p) (ha : 0≤a) :
    (∫x : ℝ in Ioi 0,-slope p a x)=1 := by
  rw [integral_neg,integral_Ioi_of_hasDerivAt_of_nonpos'
    (fun x _ => hasDerivAt_amplitude p a x) (fun x hx => slope_nonpos hp ha hx.le)
    (tendsto_amplitude hp ha)]
  simp [amplitude]
lemma integrable_cosine {p a : ℝ} (hp : 0<p) (ha : 0≤a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => amplitude p a x*Real.cos (b*x)) (Ioi 0) := by
  apply (integrable_amplitude hp ha).mono' (by unfold amplitude;fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amplitude_pos p a x)]
  exact mul_le_of_le_one_right (amplitude_pos p a x).le (Real.abs_cos_le_one _)
lemma integrable_slope_sine {p a : ℝ} (hp : 0<p) (ha : 0≤a) (b : ℝ) :
    IntegrableOn (fun x : ℝ => slope p a x*Real.sin (b*x)) (Ioi 0) := by
  apply (integrable_slope hp ha).norm.mono' (by unfold slope amplitude;fun_prop)
  filter_upwards [] with x
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (b*x))
lemma integral_by_parts {p a : ℝ} (hp : 0<p) (ha : 0≤a) (b : ℝ) :
    b*value p a b= -(∫x : ℝ in Ioi 0,slope p a x*Real.sin (b*x)) := by
  have hzero : Tendsto (fun x : ℝ => amplitude p a x*Real.sin (b*x)) (𝓝[>] 0) (𝓝 0) := by
    convert ((hasDerivAt_amplitude p a 0).continuousAt.mul
      (by fun_prop : ContinuousAt (fun x : ℝ => Real.sin (b*x)) 0)).tendsto.mono_left nhdsWithin_le_nhds using 1 <;> first | rfl | simp
  have hinfty : Tendsto (fun x : ℝ => amplitude p a x*Real.sin (b*x)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun x => ?_) (tendsto_amplitude hp ha)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amplitude_pos p a x)]
    exact mul_le_of_le_one_right (amplitude_pos p a x).le (Real.abs_sin_le_one _)
  have hv (x : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (b*x)) (b*Real.cos (b*x)) x := by
    convert ((hasDerivAt_id x).const_mul b).sin using 1 <;> simp [mul_comm]
  have hi : IntegrableOn (fun x : ℝ => amplitude p a x*(b*Real.cos (b*x))) (Ioi 0) := by
    change Integrable _ _
    convert (integrable_cosine hp ha b).const_mul b using 1
    ext x
    ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_amplitude p a x)
    (fun x _ => hv x) hi (integrable_slope_sine hp ha b) hzero hinfty
  simp only [sub_zero,zero_sub] at h
  rw [value,←integral_const_mul]
  convert h using 1
  congr 1
  ext x
  ring
/-- Uniform in the nonnegative Laplace parameter, supplying rotation-boundary domination. -/
theorem abs_value_le_inv {p a b : ℝ} (hp : 0<p) (ha : 0≤a) (hb : 0<b) :
    |value p a b|≤1/b := by
  have hi := norm_integral_le_of_norm_le (integrable_slope hp ha).neg
    (show ∀ᵐx : ℝ ∂volume.restrict (Ioi 0),‖slope p a x*Real.sin (b*x)‖≤-slope p a x from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (slope_nonpos hp ha hx.le)]
      exact mul_le_of_le_one_right (neg_nonneg.mpr (slope_nonpos hp ha hx.le)) (Real.abs_sin_le_one _))
  change ‖∫x : ℝ in Ioi 0,slope p a x*Real.sin (b*x)‖≤∫x : ℝ in Ioi 0,-slope p a x at hi
  rw [integral_neg_slope hp ha] at hi
  have hh := congrArg abs (integral_by_parts hp ha b)
  rw [abs_mul,abs_of_pos hb,abs_neg] at hh
  apply (le_div_iff₀ hb).mpr
  change |∫x : ℝ in Ioi 0,slope p a x*Real.sin (b*x)|≤1 at hi
  rw [←hh] at hi
  simpa only [mul_comm] using hi

theorem abs_value_le_gaussian {p a : ℝ} (hp : 0<p) (ha : 0≤a) (b : ℝ) :
    |value p a b|≤Real.sqrt (Real.pi/p)/2 := by
  have hi := norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq hp).integrableOn
    (show ∀ᵐx : ℝ ∂volume.restrict (Ioi 0),‖amplitude p a x*Real.cos (b*x)‖≤Real.exp (-p*x^2) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (amplitude_pos p a x)]
      exact (mul_le_of_le_one_right (amplitude_pos p a x).le (Real.abs_cos_le_one _)).trans (amplitude_le ha hx.le p))
  have hg := GaussianCosineIntegration.integral_cosine_Ioi hp (0:ℝ)
  simp only [zero_mul,Real.cos_zero,mul_one,zero_pow (by norm_num : 2≠0),neg_zero,zero_div,Real.exp_zero] at hg
  rw [hg] at hi
  exact hi

end DirichletWeylBound.GaussianLaplaceCosine
