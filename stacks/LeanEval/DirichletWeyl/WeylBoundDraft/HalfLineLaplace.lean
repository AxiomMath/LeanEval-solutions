module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineL2Damping
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfLineLaplace
open Complex MeasureTheory Set Filter HalfLineL2Damping
open scoped Topology ComplexConjugate

@[expose] def kernel (R : ℝ) (z : ℂ) (r : ℝ) : ℂ := Complex.exp (z*((r-R:ℝ):ℂ))
lemma norm_kernel (R : ℝ) (z : ℂ) (r : ℝ) : ‖kernel R z r‖=Real.exp (z.re*(r-R)) := by
  simp [kernel,Complex.norm_exp]

lemma measurable_kernel (R : ℝ) (z : ℂ) : AEStronglyMeasurable (kernel R z) volume := by
  apply Continuous.aestronglyMeasurable
  unfold kernel
  fun_prop

/-- Positive complex damping of any genuinely upper-supported L² representative is L¹. -/
theorem integrable_kernel (R : ℝ) {z : ℂ} (hz : 0<z.re) (F : H)
    (hF : ∀ᵐ r ∂volume, R<r → F r=0) :
    Integrable (fun r => kernel R z r * conj (F r)) volume := by
  apply (integrable_damped R z.re hz F hF).norm.mono'
    ((measurable_kernel R z).mul (Lp.aestronglyMeasurable F).star)
  filter_upwards [hF] with r hr
  change ‖kernel R z r * conj (F r)‖ ≤ ‖weight R z.re r * F r‖
  by_cases hle : r ≤ R
  · rw [norm_mul,norm_kernel,norm_conj,norm_mul,weight_of_le R z.re r hle,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  · simp [hr (lt_of_not_ge hle)]

/-- One linear factor is absorbed by half of a positive exponential decay rate. -/
lemma linear_exp_bound {a x : ℝ} (ha : 0<a) (hx : x≤0) :
    |x| *Real.exp (2*a*x) ≤ (1/a)*Real.exp (a*x) := by
  have hh := Real.mul_exp_neg_le_exp_neg_one (-a*x)
  have h1 : Real.exp (-1:ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h2 : (-a*x)*Real.exp (a*x) ≤ 1 := by simpa using hh.trans h1
  have h3 : |x| *Real.exp (a*x) ≤ 1/a := by
    rw [le_div_iff₀ ha,abs_of_nonpos hx]
    nlinarith
  calc
    _ = (|x| *Real.exp (a*x))*Real.exp (a*x) := by rw [show 2*a*x=a*x+a*x by ring,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- The half-line Laplace integral is genuinely holomorphic on the positive half-plane. -/
theorem hasDerivAt_centered (R : ℝ) (F : H)
    (hF : ∀ᵐ r ∂volume, R<r → F r=0) {z : ℂ} (hz : 0<z.re) :
    HasDerivAt (fun w : ℂ => ∫ r : ℝ, kernel R w r * conj (F r))
      (∫ r : ℝ, ((r-R:ℝ):ℂ)*kernel R z r * conj (F r)) z := by
  let B : ℝ → ℝ := fun r => (4/z.re)*‖weight R (z.re/4) r * F r‖
  have hB : Integrable B := (integrable_damped R (z.re/4) (by positivity) F hF).norm.const_mul _
  have hm (w : ℂ) : AEStronglyMeasurable (fun r => kernel R w r*conj (F r)) volume :=
    (measurable_kernel R w).mul (Lp.aestronglyMeasurable F).star
  have hm' : AEStronglyMeasurable (fun r => ((r-R:ℝ):ℂ)*kernel R z r*conj (F r)) volume :=
    (show AEStronglyMeasurable (fun r : ℝ => ((r-R:ℝ):ℂ)) volume by fun_prop).mul
      (measurable_kernel R z) |>.mul (Lp.aestronglyMeasurable F).star
  have hdom : ∀ᵐ r ∂volume, ∀ w ∈ Metric.ball z (z.re/2),
      ‖((r-R:ℝ):ℂ)*kernel R w r*conj (F r)‖ ≤ B r := by
    filter_upwards [hF] with r hr w hw
    by_cases hle : r ≤ R
    · have hwre : z.re/2 ≤ w.re := by
        have hh := Complex.re_le_norm (z-w)
        have hd : ‖z-w‖ < z.re/2 := by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hw
        simp only [Complex.sub_re] at hh
        linarith
      have hb := linear_exp_bound (show 0<z.re/4 by positivity) (sub_nonpos.mpr hle)
      have he : Real.exp (w.re*(r-R)) ≤ Real.exp ((z.re/2)*(r-R)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hwre (sub_nonpos.mpr hle))
      dsimp [B]
      rw [norm_mul,norm_mul,norm_kernel,norm_conj,Complex.norm_real,Real.norm_eq_abs,
        norm_mul,weight_of_le R (z.re/4) r hle,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hb' : |r-R| *Real.exp ((z.re/2)*(r-R)) ≤ (4/z.re)*Real.exp ((z.re/4)*(r-R)) := by
        simpa only [show 2*(z.re/4)=z.re/2 by ring,
          show 1/(z.re/4)=4/z.re by ring] using hb
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (norm_nonneg _)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb' (norm_nonneg (F r)))
    · simp [B,hr (lt_of_not_ge hle)]
  have hd : ∀ᵐ r ∂volume, ∀ w ∈ Metric.ball z (z.re/2),
      HasDerivAt (fun w : ℂ => kernel R w r*conj (F r))
        (((r-R:ℝ):ℂ)*kernel R w r*conj (F r)) w := by
    filter_upwards [] with r w _
    have h := (((hasDerivAt_id w).mul_const (((r-R:ℝ):ℂ))).cexp).mul_const (conj (F r))
    refine h.congr_deriv ?_
    simp only [kernel, id]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (by positivity)) (Eventually.of_forall hm)
    (integrable_kernel R hz F hF) hm' hdom hB hd).2

lemma exponential_factor (R : ℝ) (z : ℂ) (r : ℝ) :
    Complex.exp (z*(r:ℂ)) = Complex.exp (z*(R:ℂ))*kernel R z r := by
  rw [kernel,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Removing the harmless centering factor retains actual absolute integrability. -/
theorem integrable_exponential (R : ℝ) {z : ℂ} (hz : 0<z.re) (F : H)
    (hF : ∀ᵐ r ∂volume, R<r → F r=0) :
    Integrable (fun r : ℝ => Complex.exp (z*(r:ℂ))*conj (F r)) volume := by
  convert (integrable_kernel R hz F hF).const_mul (Complex.exp (z*(R:ℂ))) using 1
  funext r
  rw [← mul_assoc,← exponential_factor]

/-- The uncentered Laplace transform has the expected positive-half-plane holomorphy. -/
theorem differentiableAt_exponential (R : ℝ) (F : H)
    (hF : ∀ᵐ r ∂volume, R<r → F r=0) {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (fun w => ∫ r : ℝ, Complex.exp (w*(r:ℂ))*conj (F r)) z := by
  have he : (fun w => ∫ r : ℝ, Complex.exp (w*(r:ℂ))*conj (F r)) =
      fun w => Complex.exp (w*(R:ℂ))*(∫ r : ℝ, kernel R w r*conj (F r)) := by
    funext w
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun r => by dsimp only; rw [← mul_assoc,← exponential_factor])
  rw [he]
  exact ((differentiableAt_id.mul_const (R:ℂ)).cexp).mul
    (hasDerivAt_centered R F hF hz).differentiableAt

end DirichletWeylBound.HalfLineLaplace
