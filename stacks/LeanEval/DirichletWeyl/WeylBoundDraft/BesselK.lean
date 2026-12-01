module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselK

open Complex MeasureTheory Filter Set
open scoped Topology

/-- The classical real-axis kernel for modified Bessel K of complex order. -/
noncomputable def integrand (ν : ℂ) (x u : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cosh (u : ℂ) + ν * (u : ℂ))

/-- The conventional modified Bessel function K, represented by its convergent integral for x>0. -/
noncomputable def K (ν : ℂ) (x : ℝ) : ℂ := (1 / 2 : ℂ) * ∫ u : ℝ, integrand ν x u

noncomputable def gaussian (a R u : ℝ) : ℝ :=
  Real.exp (R ^ 2 / a) * Real.exp (-(a / 4) * u ^ 2)

lemma cosh_quadratic_lower (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h := Summable.sum_le_tsum (Finset.range 2)
    (fun n _ => show 0 ≤ u ^ (2 * n) / ((2 * n).factorial : ℝ) by rw [pow_mul]; positivity)
    (Real.hasSum_cosh u).summable
  rw [← Real.cosh_eq_tsum] at h
  simpa [Finset.sum_range_succ] using h

lemma cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

lemma exponent_le {a x R : ℝ} (ha : 0 < a) (hax : a ≤ x) (u : ℝ) :
    -x * Real.cosh u + R * |u| ≤ R ^ 2 / a - (a / 4) * u ^ 2 := by
  have hc := cosh_quadratic_lower u
  have hcx := mul_le_mul_of_nonneg_right hax (Real.cosh_pos u).le
  have hca := mul_le_mul_of_nonneg_left hc ha.le
  have hs := sq_nonneg (a * |u| - 2 * R)
  rw [sub_sq, mul_pow, sq_abs] at hs
  have hid : a * (R ^ 2 / a) = R ^ 2 := by field_simp
  have hu : |u| ^ 2 = u ^ 2 := sq_abs u
  have hyoung : R * |u| ≤ R ^ 2 / a + (a / 4) * u ^ 2 := by
    apply le_of_mul_le_mul_left (a := a) _ ha
    rw [mul_add, hid]
    nlinarith
  nlinarith

theorem norm_integrand (ν : ℂ) (x u : ℝ) :
    ‖integrand ν x u‖ = Real.exp (-x * Real.cosh u + ν.re * u) := by
  rw [integrand, Complex.norm_exp, ← Complex.ofReal_cosh]
  congr 1
  simp

theorem norm_integrand_le {a x R : ℝ} (ha : 0 < a) (hax : a ≤ x)
    {ν : ℂ} (hν : |ν.re| ≤ R) (u : ℝ) : ‖integrand ν x u‖ ≤ gaussian a R u := by
  have hp : ν.re * u ≤ R * |u| := by
    calc
      _ ≤ |ν.re * u| := le_abs_self _
      _ = |ν.re| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hν (abs_nonneg _)
  rw [norm_integrand, gaussian, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [exponent_le ha hax (R := R) u])

theorem integrable_gaussian {a : ℝ} (ha : 0 < a) (R : ℝ) : Integrable (gaussian a R) :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < a / 4)).const_mul _

theorem continuous_integrand (ν : ℂ) (x : ℝ) : Continuous (integrand ν x) := by
  unfold integrand
  fun_prop

/-- A single integrable majorant works for every x≥a>0 and every order with |Re ν|≤R. -/
theorem uniform_integrable_majorant {a : ℝ} (ha : 0 < a) (R : ℝ) :
    Integrable (gaussian a R) ∧ ∀ x : ℝ, a ≤ x → ∀ ν : ℂ, |ν.re| ≤ R → ∀ u : ℝ,
      ‖integrand ν x u‖ ≤ gaussian a R u :=
  ⟨integrable_gaussian ha R, fun _ hx _ hν u => norm_integrand_le ha hx hν u⟩

theorem integrable_integrand (ν : ℂ) {x : ℝ} (hx : 0 < x) : Integrable (integrand ν x) :=
  (integrable_gaussian hx |ν.re|).mono' (continuous_integrand ν x).aestronglyMeasurable
    (Eventually.of_forall (norm_integrand_le hx le_rfl le_rfl))

lemma norm_mul_integrand_le {a x R : ℝ} (ha : 0 < a) (hax : a ≤ x)
    {ν : ℂ} (hν : |ν.re| ≤ R) (u : ℝ) {w : ℂ} (hw : ‖w‖ ≤ Real.exp |u|) :
    ‖w * integrand ν x u‖ ≤ gaussian a (R + 1) u := by
  rw [norm_mul, norm_integrand]
  have hp : ν.re * u ≤ R * |u| := by
    calc
      _ ≤ |ν.re * u| := le_abs_self _
      _ = |ν.re| * |u| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hν (abs_nonneg _)
  calc
    _ ≤ Real.exp |u| * Real.exp (-x * Real.cosh u + ν.re * u) :=
      mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ = Real.exp (|u| + (-x * Real.cosh u + ν.re * u)) := (Real.exp_add _ _).symm
    _ ≤ gaussian a (R + 1) u := by
      rw [gaussian, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [exponent_le ha hax (R := R + 1) u]

lemma integrand_neg_order (ν : ℂ) (x u : ℝ) : integrand (-ν) x u = integrand ν x (-u) := by
  unfold integrand
  simp only [ofReal_neg, Complex.cosh_neg]
  congr 1
  ring

theorem K_neg_order (ν : ℂ) (x : ℝ) : K (-ν) x = K ν x := by
  unfold K
  simp_rw [integrand_neg_order]
  rw [integral_neg_eq_self]

local notation "conj" => starRingEnd ℂ

lemma integrand_conj (ν : ℂ) (x u : ℝ) : integrand (conj ν) x u = conj (integrand ν x u) := by
  simp only [integrand, ← Complex.ofReal_cosh, ← Complex.exp_conj, map_add, map_mul, map_neg, conj_ofReal]

theorem K_conj (ν : ℂ) (x : ℝ) : K (conj ν) x = conj (K ν x) := by
  unfold K
  rw [map_mul, ← integral_conj]
  simp only [map_div₀, map_one, map_ofNat]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (integrand_conj ν x))

theorem K_imaginary_order_im (t x : ℝ) : (K (I * t) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← K_conj]
  have he : conj (I * (t : ℂ)) = -(I * (t : ℂ)) := by simp
  rw [he, K_neg_order]

lemma integrand_imaginary_order_re (t x u : ℝ) :
    (integrand (I * t) x u).re = Real.exp (-x * Real.cosh u) * Real.cos (t * u) := by
  rw [integrand, Complex.exp_re, ← Complex.ofReal_cosh]
  simp

/-- The imaginary-order Bessel K integral is real and has the cosine kernel. -/
theorem K_imaginary_order_cosine (t : ℝ) {x : ℝ} (hx : 0 < x) :
    K (I * t) x = ((1 / 2 * ∫ u : ℝ, Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ) := by
  apply Complex.ext
  · have hi := integral_re (integrable_integrand (I * t) hx)
    change (∫ u : ℝ, (integrand (I * t) x u).re) = (∫ u : ℝ, integrand (I * t) x u).re at hi
    rw [K]
    simp only [mul_re, div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero, ofReal_re]
    rw [← hi]
    simp only [integrand_imaginary_order_re]
  · simpa using K_imaginary_order_im t x

lemma norm_cosh_real_le (u : ℝ) : ‖Complex.cosh (u : ℂ)‖ ≤ Real.exp |u| := by
  rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos u)]
  exact cosh_le_exp_abs u

lemma hasDerivAt_integrand_x (ν : ℂ) (x u : ℝ) :
    HasDerivAt (fun x : ℝ => integrand ν x u) (-Complex.cosh (u : ℂ) * integrand ν x u) x := by
  have h := ((((hasDerivAt_id x).ofReal_comp.neg).mul_const (Complex.cosh (u : ℂ))).add_const
    (ν * (u : ℂ))).cexp
  refine h.congr_deriv ?_
  simp only [integrand, id_eq, Complex.ofReal_one, one_mul, mul_one, Pi.neg_apply]
  ring

/-- Actual differentiation in the positive real argument, justified by a local Gaussian majorant. -/
theorem hasDerivAt_K_x_integral (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K ν)
      ((1 / 2 : ℂ) * ∫ u : ℝ, -Complex.cosh (u : ℂ) * integrand ν x u) x := by
  have hnhds : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (integrand ν y) volume :=
    Eventually.of_forall fun y => (continuous_integrand ν y).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun u : ℝ => -Complex.cosh (u : ℂ) * integrand ν x u) volume := by
    apply Continuous.aestronglyMeasurable
    exact (by fun_prop : Continuous (fun u : ℝ => -Complex.cosh (u : ℂ))).mul (continuous_integrand ν x)
  have hdom : ∀ᵐ u : ℝ, ∀ y ∈ Ioi (x / 2),
      ‖-Complex.cosh (u : ℂ) * integrand ν y u‖ ≤ gaussian (x / 2) (|ν.re| + 1) u := by
    apply Eventually.of_forall
    intro u y hy
    exact norm_mul_integrand_le (by positivity) (le_of_lt hy) le_rfl u
      (by simpa only [norm_neg] using norm_cosh_real_le u)
  have hd : ∀ᵐ u : ℝ, ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun y : ℝ => integrand ν y u) (-Complex.cosh (u : ℂ) * integrand ν y u) y :=
    Eventually.of_forall fun u y _ => hasDerivAt_integrand_x ν y u
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hmeas
    (integrable_integrand ν hx) hmeas' hdom (integrable_gaussian (by positivity) _) hd
  exact h.2.const_mul (1 / 2 : ℂ)

lemma integrand_order_add_one (ν : ℂ) (x u : ℝ) :
    integrand (ν + 1) x u = Complex.exp (u : ℂ) * integrand ν x u := by
  rw [integrand, integrand, ← Complex.exp_add]
  congr 1
  ring

lemma integrand_order_sub_one (ν : ℂ) (x u : ℝ) :
    integrand (ν - 1) x u = Complex.exp (-(u : ℂ)) * integrand ν x u := by
  rw [integrand, integrand, ← Complex.exp_add]
  congr 1
  ring

lemma integrand_derivative_symmetric (ν : ℂ) (x u : ℝ) :
    -Complex.cosh (u : ℂ) * integrand ν x u =
      -(integrand (ν + 1) x u + integrand (ν - 1) x u) / 2 := by
  rw [integrand_order_add_one, integrand_order_sub_one, Complex.cosh]
  ring

/-- The standard symmetric argument-derivative recurrence of modified Bessel K. -/
theorem hasDerivAt_K_x (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K ν) (-(K (ν + 1) x + K (ν - 1) x) / 2) x := by
  refine (hasDerivAt_K_x_integral ν hx).congr_deriv ?_
  simp_rw [integrand_derivative_symmetric]
  rw [integral_div, integral_neg, integral_add (integrable_integrand (ν + 1) hx)
    (integrable_integrand (ν - 1) hx)]
  unfold K
  ring

theorem differentiableOn_K_x (ν : ℂ) : DifferentiableOn ℝ (K ν) (Ioi 0) :=
  fun _ hx => (hasDerivAt_K_x ν hx).differentiableAt.differentiableWithinAt

lemma hasDerivAt_integrand_order (ν : ℂ) (x u : ℝ) :
    HasDerivAt (fun ν : ℂ => integrand ν x u) ((u : ℂ) * integrand ν x u) ν := by
  have h := (((hasDerivAt_id ν).mul_const (u : ℂ)).const_add
    (-(x : ℂ) * Complex.cosh (u : ℂ))).cexp
  refine h.congr_deriv ?_
  simp only [integrand, id_eq, Complex.ofReal_one, one_mul, mul_one]
  ring

/-- The order derivative is obtained from the actual integral with no domination assumption. -/
theorem hasDerivAt_K_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun ν : ℂ => K ν x)
      ((1 / 2 : ℂ) * ∫ u : ℝ, (u : ℂ) * integrand ν x u) ν := by
  have hnhds : Metric.ball ν 1 ∈ 𝓝 ν := Metric.ball_mem_nhds ν (by norm_num)
  have hmeas : ∀ᶠ μ in 𝓝 ν, AEStronglyMeasurable (integrand μ x) volume :=
    Eventually.of_forall fun μ => (continuous_integrand μ x).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) * integrand ν x u) volume := by
    exact (Complex.continuous_ofReal.mul (continuous_integrand ν x)).aestronglyMeasurable
  have hdom : ∀ᵐ u : ℝ, ∀ μ ∈ Metric.ball ν 1,
      ‖(u : ℂ) * integrand μ x u‖ ≤ gaussian x (‖ν‖ + 1 + 1) u := by
    apply Eventually.of_forall
    intro u μ hμ
    have hdist : ‖μ - ν‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hμ
    have hμnorm : |μ.re| ≤ ‖ν‖ + 1 :=
      (Complex.abs_re_le_norm μ).trans (by linarith [norm_le_norm_sub_add μ ν])
    apply norm_mul_integrand_le hx le_rfl hμnorm u
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |u|]
  have hd : ∀ᵐ u : ℝ, ∀ μ ∈ Metric.ball ν 1,
      HasDerivAt (fun μ : ℂ => integrand μ x u) ((u : ℂ) * integrand μ x u) μ :=
    Eventually.of_forall fun u μ _ => hasDerivAt_integrand_order μ x u
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds hmeas
    (integrable_integrand ν hx) hmeas' hdom (integrable_gaussian hx _) hd
  exact h.2.const_mul (1 / 2 : ℂ)

theorem differentiable_K_order {x : ℝ} (hx : 0 < x) : Differentiable ℂ (fun ν => K ν x) :=
  fun ν => (hasDerivAt_K_order ν hx).differentiableAt

/-- Modified Bessel K is entire in its complex order for each positive real argument. -/
theorem analyticOnNhd_K_order {x : ℝ} (hx : 0 < x) : AnalyticOnNhd ℂ (fun ν => K ν x) univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_K_order hx)

/-- The standard half-line cosine representation at imaginary order. -/
theorem K_imaginary_order_cosine_Ioi (t : ℝ) {x : ℝ} (hx : 0 < x) :
    K (I * t) x = ((∫ u : ℝ in Ioi 0, Real.exp (-x * Real.cosh u) * Real.cos (t * u) : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun u => Real.exp (-x * Real.cosh u) * Real.cos (t * u)
  have hf : Integrable f := by
    have hr := (integrable_integrand (I * t) hx).re
    change Integrable (fun u : ℝ => (integrand (I * t) x u).re) at hr
    simpa only [integrand_imaginary_order_re] using hr
  have he (u : ℝ) : f (-u) = f u := by simp [f]
  have hn := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at hn
  simp_rw [he] at hn
  have hs := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hf
  change (∫ u : ℝ in Ioi 0, f u) + ∫ u : ℝ in (Ioi 0)ᶜ, f u = ∫ u : ℝ, f u at hs
  rw [compl_Ioi, ← hn] at hs
  rw [K_imaginary_order_cosine t hx]
  congr 1
  change 1 / 2 * ∫ u : ℝ, f u = ∫ u : ℝ in Ioi 0, f u
  linarith

lemma integrand_sinh (ν : ℂ) (x u : ℝ) :
    Complex.sinh (u : ℂ) * integrand ν x u =
      (integrand (ν + 1) x u - integrand (ν - 1) x u) / 2 := by
  rw [integrand_order_add_one, integrand_order_sub_one, Complex.sinh]
  ring

lemma hasDerivAt_integrand_u (ν : ℂ) (x u : ℝ) :
    HasDerivAt (integrand ν x)
      (ν * integrand ν x u - (x : ℂ) / 2 * (integrand (ν + 1) x u - integrand (ν - 1) x u)) u := by
  have h := (((Real.hasDerivAt_cosh u).ofReal_comp.const_mul (-(x : ℂ))).add
    ((hasDerivAt_id u).ofReal_comp.const_mul ν)).cexp
  have hraw : HasDerivAt (integrand ν x)
      ((-(x : ℂ) * Complex.sinh (u : ℂ) + ν) * integrand ν x u) u := by
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h
      (Eventually.of_forall fun v => ?_)) ?_
    · simp [integrand, Complex.ofReal_cosh]
    · simp [integrand, Complex.ofReal_cosh, Complex.ofReal_sinh]
      ring
  refine hraw.congr_deriv ?_
  rw [add_mul]
  have hsi := integrand_sinh ν x u
  linear_combination -(x : ℂ) * hsi

theorem integrand_tendsto_zero (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (integrand ν x) (cocompact ℝ) (𝓝 0) := by
  have hg := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < x / 4) 0
  simp only [Real.rpow_zero, one_mul] at hg
  apply squeeze_zero_norm (norm_integrand_le hx le_rfl (ν := ν) le_rfl)
  change Tendsto (fun u => Real.exp (|ν.re| ^ 2 / x) * Real.exp (-(x / 4) * u ^ 2)) (cocompact ℝ) (𝓝 0)
  simpa only [mul_zero] using hg.const_mul (Real.exp (|ν.re| ^ 2 / x))

/-- Integration of the actual u derivative has zero boundary contribution at both infinities. -/
theorem integral_u_derivative_zero (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ, ν * integrand ν x u - (x : ℂ) / 2 *
      (integrand (ν + 1) x u - integrand (ν - 1) x u)) = 0 := by
  have hi := ((integrable_integrand ν hx).const_mul ν).sub
    (((integrable_integrand (ν + 1) hx).sub (integrable_integrand (ν - 1) hx)).const_mul ((x : ℂ) / 2))
  have hz := integrand_tendsto_zero ν hx
  simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_integrand_u ν x) hi (hz.mono_left atBot_le_cocompact) (hz.mono_left atTop_le_cocompact)

/-- The standard adjacent-order recurrence, proved by a justified whole-line integration by parts. -/
theorem K_order_recurrence (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * (K (ν + 1) x - K (ν - 1) x) = 2 * ν * K ν x := by
  have h := integral_u_derivative_zero ν hx
  have hip : Integrable (fun u : ℝ => integrand (ν + 1) x u - integrand (ν - 1) x u) :=
    (integrable_integrand (ν + 1) hx).sub (integrable_integrand (ν - 1) hx)
  rw [integral_sub ((integrable_integrand ν hx).const_mul ν) (hip.const_mul ((x : ℂ) / 2)),
    integral_const_mul, integral_const_mul,
    integral_sub (integrable_integrand (ν + 1) hx) (integrable_integrand (ν - 1) hx)] at h
  unfold K
  linear_combination -h

/-- The nonsymmetric conventional derivative recurrence. -/
theorem hasDerivAt_K_x_standard (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K ν) (ν / (x : ℂ) * K ν x - K (ν + 1) x) x := by
  refine (hasDerivAt_K_x ν hx).congr_deriv ?_
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := K_order_recurrence ν hx
  apply mul_left_cancel₀ hxC
  field_simp
  linear_combination h

end DirichletWeylBound.BesselK
