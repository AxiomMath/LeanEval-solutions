module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselJ

open Complex MeasureTheory Filter Set
open scoped Topology

local notation "conj" => starRingEnd ℂ

/-- The Poisson weight; endpoints are irrelevant to its Lebesgue integral. -/
noncomputable def weight (ν : ℂ) (u : ℝ) : ℂ :=
  ((1 - u ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)

noncomputable def integrand (ν : ℂ) (x u : ℝ) : ℂ :=
  Complex.exp (I * (x : ℂ) * (u : ℂ)) * weight ν u

noncomputable def poissonIntegral (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ u in Ioo (-1 : ℝ) 1, integrand ν x u

/-- The classical Poisson-integral normalization of the first-kind Bessel function.
Its defining integral converges for Re ν > -1/2. -/
noncomputable def J (ν : ℂ) (x : ℝ) : ℂ :=
  ((x / 2 : ℝ) : ℂ) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)) *
    poissonIntegral ν x

lemma one_sub_sq_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith [mul_pos (by linarith [hu.2] : 0 < 1 - u) (by linarith [hu.1] : 0 < 1 + u)]

lemma weight_beta (ν : ℂ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    weight ν u = (4 : ℂ) ^ (ν - 1 / 2) *
      ((((u + 1) / 2 : ℝ) : ℂ) ^ (ν - 1 / 2) *
        (1 - (((u + 1) / 2 : ℝ) : ℂ)) ^ (ν - 1 / 2)) := by
  have hp : 0 ≤ (u + 1) / 2 := by linarith [hu.1]
  have hq : 0 ≤ 1 - (u + 1) / 2 := by linarith [hu.2]
  have he : 1 - u ^ 2 = 4 * ((u + 1) / 2 * (1 - (u + 1) / 2)) := by ring
  unfold weight
  rw [he, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg hp hq)]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hp hq]
  push_cast
  rfl

/-- Both endpoint singularities are integrable, by an affine beta substitution. -/
theorem intervalIntegrable_weight {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    IntervalIntegrable (weight ν) volume (-1) 1 := by
  have hp : 0 < (ν + 1 / 2).re := by norm_num; linarith
  have hb := Complex.betaIntegral_convergent hp hp
  have hc := (hb.comp_mul_left (c := (1 / 2 : ℝ))).comp_add_right 1
  norm_num only [div_one, zero_div, one_div_div, one_mul, zero_sub, sub_self] at hc
  have hc' : IntervalIntegrable (fun u : ℝ =>
      ((((u + 1) / 2 : ℝ) : ℂ) ^ (ν - 1 / 2) *
        (1 - (((u + 1) / 2 : ℝ) : ℂ)) ^ (ν - 1 / 2))) volume (-1) 1 := by
    convert hc using 1
    ext u
    push_cast
    congr 2 <;> ring
  apply (hc'.const_mul ((4 : ℂ) ^ (ν - 1 / 2))).congr_uIoo
  intro u hu
  rw [uIoo_of_lt (by norm_num : (-1 : ℝ) < 1)] at hu
  exact (weight_beta ν hu).symm

theorem integrable_weight {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    IntegrableOn (weight ν) (Ioo (-1) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (intervalIntegrable_weight hν)

lemma norm_integrand (ν : ℂ) (x u : ℝ) : ‖integrand ν x u‖ = ‖weight ν u‖ := by
  rw [integrand, norm_mul, Complex.norm_exp]
  simp

lemma norm_weight (ν : ℂ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖weight ν u‖ = (1 - u ^ 2) ^ (ν.re - 1 / 2) := by
  rw [weight, Complex.norm_cpow_eq_rpow_re_of_pos (one_sub_sq_pos hu)]
  congr 1
  norm_num

/-- Genuine absolute convergence of the defining oscillatory integral. -/
theorem integrable_integrand {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    IntegrableOn (integrand ν x) (Ioo (-1) 1) := by
  have hi := (intervalIntegrable_weight hν).continuousOn_mul
    (show ContinuousOn (fun u : ℝ => Complex.exp (I * (x : ℂ) * (u : ℂ)))
      (uIcc (-1) 1) from (by fun_prop : Continuous _).continuousOn)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi

lemma integrable_weight_norm {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (ν.re - 1 / 2)) (Ioo (-1) 1) := by
  apply (integrable_weight hν).norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact norm_weight ν hu

/-- The exact arcsine mass used in the imaginary-order estimate. -/
theorem integral_weight_half :
    (∫ u in Ioo (-1 : ℝ) 1, (1 - u ^ 2) ^ (-(1 / 2 : ℝ))) = Real.pi := by
  have hi := integrable_weight_norm (ν := 0) (by norm_num)
  norm_num only [zero_re, zero_sub] at hi
  have he (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 - u ^ 2) := by
    rw [Real.rpow_neg (one_sub_sq_pos hu).le]
    simp only [Real.sqrt_eq_rpow, one_div]
  have hi' : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 2)) volume (-1) 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact he u hu
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    Real.continuous_arcsin.continuousOn
    (fun u hu => Real.hasDerivAt_arcsin (ne_of_gt hu.1) (ne_of_lt hu.2)) hi'
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at hd
  simp only [Real.arcsin_one, Real.arcsin_neg_one] at hd
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, 1 / Real.sqrt (1 - u ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo he
    _ = _ := by linarith

/-- Euler reflection on the vertical line Re z=1/2. -/
theorem norm_Gamma_half_imaginary_sq (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + I * (τ : ℂ))‖ ^ 2 = Real.pi / Real.cosh (Real.pi * τ) := by
  have hc : 1 - (1 / 2 + I * (τ : ℂ)) = conj (1 / 2 + I * (τ : ℂ)) := by
    simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hs : Complex.sin ((Real.pi : ℂ) * (1 / 2 + I * (τ : ℂ))) =
      (Real.cosh (Real.pi * τ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + I * (τ : ℂ)) =
      (Real.pi : ℂ) / 2 + ((Real.pi * τ : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.sin_add_mul_I, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
    simp only [one_mul, zero_mul, add_zero, Complex.ofReal_cosh]
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub (1 / 2 + I * (τ : ℂ)))
  rw [hc, Complex.Gamma_conj, norm_mul, norm_conj, hs, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)] at h
  simpa only [pow_two] using h

theorem norm_Gamma_half_imaginary (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + I * (τ : ℂ))‖ =
      Real.sqrt Real.pi / Real.sqrt (Real.cosh (Real.pi * τ)) := by
  rw [← Real.sqrt_div Real.pi_pos.le]
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
    (norm_Gamma_half_imaginary_sq τ).symm |>.symm

/-- Uniform imaginary-order control, with the exact normalization constant. -/
theorem norm_J_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖J (I * (τ : ℂ)) x‖ ≤ Real.sqrt (Real.cosh (Real.pi * τ)) := by
  have hi : ‖poissonIntegral (I * (τ : ℂ)) x‖ ≤ Real.pi := by
    have hb := norm_integral_le_of_norm_le
      (integrable_weight_norm (ν := 0) (by norm_num))
      (show ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
        ‖integrand (I * (τ : ℂ)) x u‖ ≤ (1 - u ^ 2) ^ ((0 : ℂ).re - 1 / 2) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_integrand, norm_weight _ hu]
        simp)
    simpa only [poissonIntegral, zero_re, zero_sub, integral_weight_half] using hb
  rw [J, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self, Real.rpow_zero]
  rw [add_comm (I * (τ : ℂ)), norm_Gamma_half_imaginary]
  calc
    _ ≤ 1 / (Real.sqrt Real.pi *
        (Real.sqrt Real.pi / Real.sqrt (Real.cosh (Real.pi * τ)))) * Real.pi := by
      gcongr
    _ = _ := by
      have hp := Real.sq_sqrt Real.pi_pos.le
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi * τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp
      nlinarith

lemma weight_neg (ν : ℂ) (u : ℝ) : weight ν (-u) = weight ν u := by
  simp only [weight, neg_sq]

lemma ofReal_cpow_conj {r : ℝ} (hr : 0 < r) (ν : ℂ) :
    (r : ℂ) ^ (conj ν) = conj ((r : ℂ) ^ ν) := by
  simpa only [Complex.conj_ofReal] using Complex.cpow_conj (r : ℂ) ν
    (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne)

lemma weight_conj (ν : ℂ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    weight (conj ν) u = conj (weight ν u) := by
  have h := ofReal_cpow_conj (one_sub_sq_pos hu) (ν - 1 / 2)
  simpa only [weight, map_sub, map_div₀, map_one, map_ofNat] using h

lemma integrand_conj_neg (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    integrand (conj ν) x u = conj (integrand ν x (-u)) := by
  rw [integrand, integrand, weight_neg, weight_conj ν hu, map_mul, ← Complex.exp_conj]
  congr 2
  simp

lemma integral_reflect (f : ℝ → ℂ) :
    (∫ u in Ioo (-1 : ℝ) 1, f (-u)) = ∫ u in Ioo (-1 : ℝ) 1, f u := by
  have h := intervalIntegral.integral_comp_neg (f := f) (a := (-1 : ℝ)) (b := 1)
  simpa only [neg_neg, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] using h

theorem poissonIntegral_conj (ν : ℂ) (x : ℝ) :
    poissonIntegral (conj ν) x = conj (poissonIntegral ν x) := by
  rw [poissonIntegral, poissonIntegral, ← integral_conj]
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, conj (integrand ν x (-u)) :=
      setIntegral_congr_fun measurableSet_Ioo (fun u hu => integrand_conj_neg ν x hu)
    _ = _ := integral_reflect (fun u => conj (integrand ν x u))

/-- Conjugation at all admissible orders; no unproved special-function identity is used. -/
theorem J_conj (ν : ℂ) {x : ℝ} (hx : 0 < x) : J (conj ν) x = conj (J ν x) := by
  rw [J, J, ofReal_cpow_conj (by positivity) ν, poissonIntegral_conj, map_mul,
    map_div₀, map_mul, Complex.conj_ofReal]
  congr 2
  rw [← Complex.Gamma_conj]
  congr 1
  simp only [map_add, map_div₀, map_one, map_ofNat]

theorem J_imaginary_conj (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    J (-I * (τ : ℂ)) x = conj (J (I * (τ : ℂ)) x) := by
  simpa only [map_mul, Complex.conj_I, Complex.conj_ofReal] using J_conj (I * (τ : ℂ)) hx

lemma hasDerivAt_integrand_x (ν : ℂ) (x u : ℝ) :
    HasDerivAt (fun y : ℝ => integrand ν y u) (I * (u : ℂ) * integrand ν x u) x := by
  have h := (((hasDerivAt_id x).ofReal_comp.const_mul I).mul_const (u : ℂ)).cexp.mul_const (weight ν u)
  refine h.congr_deriv ?_
  simp only [integrand, id_eq, Complex.ofReal_one, mul_one]
  ring

lemma norm_integrand_deriv_le (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖I * (u : ℂ) * integrand ν x u‖ ≤ ‖weight ν u‖ := by
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_integrand]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)

/-- Differentiation under the integral has an integrable bound uniform for all real x. -/
theorem hasDerivAt_poissonIntegral {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    HasDerivAt (poissonIntegral ν)
      (∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * integrand ν x u) x := by
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (integrand ν y) (volume.restrict (Ioo (-1) 1)) :=
    Eventually.of_forall fun y => (integrable_integrand hν y).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun u : ℝ => I * (u : ℂ) * integrand ν x u)
      (volume.restrict (Ioo (-1) 1)) :=
    (by fun_prop : Continuous (fun u : ℝ => I * (u : ℂ))).aestronglyMeasurable.mul
      (integrable_integrand hν x).aestronglyMeasurable
  have hb : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ y ∈ (univ : Set ℝ),
      ‖I * (u : ℂ) * integrand ν y u‖ ≤ ‖weight ν u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact fun y _ => norm_integrand_deriv_le ν y hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (by simp) hm
    (integrable_integrand hν x) hm' hb (integrable_weight hν).norm
    (Eventually.of_forall fun u y _ => hasDerivAt_integrand_x ν y u)).2

theorem continuous_poissonIntegral {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    Continuous (poissonIntegral ν) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_poissonIntegral hν x).continuousAt

/-- Actual x differentiation of the Poisson-normalized Bessel function. -/
theorem hasDerivAt_J {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J ν)
      ((ν * ((x / 2 : ℝ) : ℂ) ^ (ν - 1) / 2 /
        ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))) * poissonIntegral ν x +
      (((x / 2 : ℝ) : ℂ) ^ ν /
        ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))) *
        ∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * integrand ν x u) x := by
  have hp := ((hasDerivAt_id (x : ℂ)).div_const 2).cpow_const
    (c := ν) (by simpa only [id_eq, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.mpr (show 0 < x / 2 by positivity))
  have hp' := (hp.div_const ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))).comp_ofReal
  have hf : J ν = (fun y : ℝ => (id (y : ℂ) / 2) ^ ν /
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))) * poissonIntegral ν := by
    funext y
    simp only [J, Pi.mul_apply, id_eq, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [hf]
  refine (hp'.mul (hasDerivAt_poissonIntegral hν x)).congr_deriv ?_
  simp only [id_eq, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem continuousOn_J {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) :
    ContinuousOn (J ν) (Ioi 0) :=
  fun _ hx => (hasDerivAt_J hν hx).continuousAt.continuousWithinAt

/-- The cosh denominator in the plus transform absorbs the imaginary-order growth. -/
theorem norm_J_two_imaginary_div_cosh_le (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖J (I * (2 * t : ℝ)) x / (Real.cosh (Real.pi * t) : ℂ)‖ ≤ Real.sqrt 2 := by
  have hc := Real.cosh_pos (Real.pi * t)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  apply (norm_J_imaginary_le (2 * t) hx).trans
  have he : Real.cosh (Real.pi * (2 * t)) ≤ 2 * Real.cosh (Real.pi * t) ^ 2 := by
    rw [show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
  calc
    _ ≤ Real.sqrt (2 * Real.cosh (Real.pi * t) ^ 2) := Real.sqrt_le_sqrt he
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]

lemma continuousOn_raised_integrand {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    ContinuousOn (integrand (ν + 1) x) (Icc (-1) 1) := by
  have hp : 0 < (ν + 1 - 1 / 2).re := by norm_num; linarith
  apply ContinuousOn.mul (by fun_prop)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply (Complex.continuousAt_cpow_const_of_re_pos (Or.inl ?_) hp).comp
    (by fun_prop : ContinuousAt (fun u : ℝ => ((1 - u ^ 2 : ℝ) : ℂ)) u)
  change 0 ≤ 1 - u ^ 2
  nlinarith [mul_nonneg (by linarith [hu.2] : 0 ≤ 1 - u)
    (by linarith [hu.1] : 0 ≤ 1 + u)]

lemma raised_integrand_endpoint {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    integrand (ν + 1) x (-1) = 0 ∧ integrand (ν + 1) x 1 = 0 := by
  have hn : ν + 1 - 1 / 2 ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    norm_num at hre
    linarith
  norm_num only [integrand, weight, neg_one_sq, one_pow, sub_self, Complex.ofReal_zero,
    Complex.zero_cpow hn, mul_zero, and_self]

lemma hasDerivAt_raised_integrand {ν : ℂ} (_hν : -(1 / 2 : ℝ) < ν.re)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (integrand (ν + 1) x)
      (I * (x : ℂ) * integrand (ν + 1) x u -
        (2 * ν + 1) * ((u : ℂ) * integrand ν x u)) u := by
  have hw := ((hasDerivAt_const (u : ℂ) 1).sub ((hasDerivAt_id (u : ℂ)).pow 2)).cpow_const
    (c := ν + 1 - 1 / 2) (by
      simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using
        Complex.ofReal_mem_slitPlane.mpr (one_sub_sq_pos hu))
  have he := ((hasDerivAt_id u).ofReal_comp.const_mul (I * (x : ℂ))).cexp
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq (he.mul hw.comp_ofReal)
    (Eventually.of_forall fun v => ?_)) ?_
  · simp only [integrand, weight, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  · simp only [integrand, weight, Pi.sub_apply, Pi.pow_apply, id_eq, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, mul_one, zero_sub, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      show ν + 1 - 1 / 2 - 1 = ν - 1 / 2 by ring]
    ring

lemma integrable_u_integrand {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) * integrand ν x u) (Ioo (-1) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
    (integrable_integrand hν x)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    (hi.continuousOn_mul Complex.continuous_ofReal.continuousOn)

/-- Actual integration by parts; the positive exponent makes both endpoint terms vanish. -/
theorem poissonIntegral_raising {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    (2 * ν + 1) * (∫ u in Ioo (-1 : ℝ) 1, (u : ℂ) * integrand ν x u) =
      I * (x : ℂ) * poissonIntegral (ν + 1) x := by
  have hp : -(1 / 2 : ℝ) < (ν + 1).re := by norm_num; linarith
  have hi := ((integrable_integrand hp x).const_mul (I * (x : ℂ))).sub
    ((integrable_u_integrand hν x).const_mul (2 * ν + 1))
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (continuousOn_raised_integrand hν x)
    (fun u hu => hasDerivAt_raised_integrand hν x hu)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi)
  rw [(raised_integrand_endpoint hν x).1, (raised_integrand_endpoint hν x).2, sub_self,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    integral_sub ((integrable_integrand hp x).const_mul _) ((integrable_u_integrand hν x).const_mul _),
    integral_const_mul, integral_const_mul] at hd
  exact (sub_eq_zero.mp hd).symm

lemma cpow_sub_one {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    (x : ℂ) ^ (ν - 1) = (x : ℂ) ^ ν / (x : ℂ) := by
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]

/-- The standard first-order Bessel recurrence, derived from the actual Poisson integral. -/
theorem hasDerivAt_J_standard {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J ν) (ν / (x : ℂ) * J ν x - J (ν + 1) x) x := by
  have hp : 0 < (ν + 1 / 2).re := by norm_num; linarith
  have hn : ν + 1 / 2 ≠ 0 := fun he => by simp only [he, zero_re, lt_self_iff_false] at hp
  have hg := Complex.Gamma_ne_zero_of_re_pos hp
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hu := poissonIntegral_raising hν x
  have hi : (∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * integrand ν x u) =
      -(x : ℂ) / (2 * ν + 1) * poissonIntegral (ν + 1) x := by
    rw [show (fun u : ℝ => I * (u : ℂ) * integrand ν x u) =
      (fun u : ℝ => I * ((u : ℂ) * integrand ν x u)) by funext u; ring, integral_const_mul]
    have hn' : 2 * ν + 1 ≠ 0 := by intro he; apply hn; linear_combination he / 2
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hn').mpr
    have hh := congrArg (fun z : ℂ => I * z) hu
    simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hh
    linear_combination hh
  convert hasDerivAt_J hν hx using 1
  rw [hi, J, J, cpow_sub_one (by positivity : 0 < x / 2),
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (show x / 2 ≠ 0 by positivity)), Complex.cpow_one,
    show ν + 1 + 1 / 2 = (ν + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hn]
  push_cast
  field_simp
  ring

lemma integrand_order_add_one (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    integrand (ν + 1) x u = (1 - (u : ℂ) ^ 2) * integrand ν x u := by
  have hn := Complex.ofReal_ne_zero.mpr (one_sub_sq_pos hu).ne'
  rw [integrand, integrand, weight, weight,
    show ν + 1 - 1 / 2 = (ν - 1 / 2) + 1 by ring, Complex.cpow_add _ _ hn,
    Complex.cpow_one]
  push_cast
  ring

/-- A second actual dominated derivative, identified with the adjacent-order integral. -/
theorem hasDerivAt_poissonIntegral_deriv {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    HasDerivAt (deriv (poissonIntegral ν)) (poissonIntegral (ν + 1) x - poissonIntegral ν x) x := by
  have hp : -(1 / 2 : ℝ) < (ν + 1).re := by norm_num; linarith
  have hi (y : ℝ) : IntegrableOn (fun u : ℝ => I * (u : ℂ) * integrand ν y u) (Ioo (-1) 1) := by
    simpa only [IntegrableOn, mul_assoc] using (integrable_u_integrand hν y).const_mul I
  have hm := ((integrable_integrand hp x).sub (integrable_integrand hν x)).aestronglyMeasurable
  have hb : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ y ∈ (univ : Set ℝ),
      ‖integrand (ν + 1) y u - integrand ν y u‖ ≤ ‖weight (ν + 1) u‖ + ‖weight ν u‖ := by
    exact Eventually.of_forall fun u y _ => by
      simpa only [norm_integrand] using (norm_sub_le (integrand (ν + 1) y u) (integrand ν y u))
  have hd : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ y ∈ (univ : Set ℝ),
      HasDerivAt (fun y => I * (u : ℂ) * integrand ν y u)
        (integrand (ν + 1) y u - integrand ν y u) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro y _
    refine ((hasDerivAt_integrand_x ν y u).const_mul (I * (u : ℂ))).congr_deriv ?_
    rw [integrand_order_add_one ν y hu]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (by simp)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi x) hm hb
    ((integrable_weight hp).norm.add (integrable_weight hν).norm) hd).2
  have he : deriv (poissonIntegral ν) = fun y =>
      ∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * integrand ν y u :=
    funext fun y => (hasDerivAt_poissonIntegral hν y).deriv
  rw [he]
  simpa only [integral_sub (integrable_integrand hp x) (integrable_integrand hν x), poissonIntegral] using h

lemma poissonIntegral_differential_equation {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    (x : ℂ) * deriv (deriv (poissonIntegral ν)) x +
      (2 * ν + 1) * deriv (poissonIntegral ν) x + (x : ℂ) * poissonIntegral ν x = 0 := by
  rw [(hasDerivAt_poissonIntegral_deriv hν x).deriv, (hasDerivAt_poissonIntegral hν x).deriv]
  have hu := congrArg (fun z : ℂ => I * z) (poissonIntegral_raising hν x)
  have he : (∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * integrand ν x u) =
      I * ∫ u in Ioo (-1 : ℝ) 1, (u : ℂ) * integrand ν x u := by
    simp_rw [mul_assoc I]
    exact integral_const_mul _ _
  rw [he]
  simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hu
  linear_combination hu

noncomputable def normalization (ν : ℂ) (x : ℝ) : ℂ :=
  ((x / 2 : ℝ) : ℂ) ^ ν / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))

lemma J_eq_normalization (ν : ℂ) : J ν = normalization ν * poissonIntegral ν := rfl

lemma hasDerivAt_normalization (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (normalization ν) (ν / (x : ℂ) * normalization ν x) x := by
  have hp := ((hasDerivAt_id (x : ℂ)).div_const 2).cpow_const
    (c := ν) (by simpa only [id_eq, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.mpr (show 0 < x / 2 by positivity))
  have h := (hp.div_const ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2))).comp_ofReal
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h
    (Eventually.of_forall fun y => ?_)) ?_
  · simp only [normalization, id_eq, Complex.ofReal_div, Complex.ofReal_ofNat]
  · simp only [normalization, id_eq, ← Complex.ofReal_div, ← Complex.ofReal_ofNat]
    rw [cpow_sub_one (by positivity : 0 < x / 2)]
    push_cast
    ring

lemma hasDerivAt_normalization_deriv (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (normalization ν))
      (ν * (ν - 1) / (x : ℂ) ^ 2 * normalization ν x) x := by
  have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd := ((hasDerivAt_const x ν).div (hasDerivAt_id x).ofReal_comp hxC).mul
    (hasDerivAt_normalization ν hx)
  have he : deriv (normalization ν) =ᶠ[𝓝 x] fun y => ν / (y : ℂ) * normalization ν y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_normalization ν hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Eventually.of_forall fun y => ?_)) ?_
  · rfl
  · simp only [Pi.div_apply, id_eq, Complex.ofReal_one, mul_one, zero_mul, zero_sub]
    field_simp
    ring

/-- The classical Bessel differential equation for the Poisson-normalized function. -/
theorem bessel_differential_equation {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re)
    {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv (J ν)) x + (x : ℂ) * deriv (J ν) x +
      ((x : ℂ) ^ 2 - ν ^ 2) * J ν x = 0 := by
  have hp := hasDerivAt_normalization ν hx
  have hp' := hasDerivAt_normalization_deriv ν hx
  have ha := hasDerivAt_poissonIntegral hν x
  have ha' := hasDerivAt_poissonIntegral_deriv hν x
  have hj : HasDerivAt (J ν)
      (deriv (normalization ν) x * poissonIntegral ν x +
        normalization ν x * deriv (poissonIntegral ν) x) x := by
    rw [hp.deriv, ha.deriv, J_eq_normalization]
    exact hp.mul ha
  have he : deriv (J ν) =ᶠ[𝓝 x] fun y =>
      deriv (normalization ν) y * poissonIntegral ν y +
        normalization ν y * deriv (poissonIntegral ν) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hpY := hasDerivAt_normalization ν hy
    have haY := hasDerivAt_poissonIntegral hν y
    rw [hpY.deriv, haY.deriv, J_eq_normalization]
    exact (hpY.mul haY).deriv
  have hj' := (hp'.mul ha).add (hp.mul ha')
  have hj'' := hj'.congr_of_eventuallyEq he
  rw [hj''.deriv, hj.deriv, hp.deriv, ha.deriv]
  have hode := poissonIntegral_differential_equation hν x
  rw [ha'.deriv, ha.deriv] at hode
  change _ + _ + ((x : ℂ) ^ 2 - ν ^ 2) * (normalization ν x * poissonIntegral ν x) = 0
  have hxC := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp
  linear_combination (x : ℂ) * normalization ν x * hode

/-- Continuity along the whole imaginary-order axis, with an x-independent integrable majorant. -/
theorem continuous_poissonIntegral_imaginary (x : ℝ) :
    Continuous (fun τ : ℝ => poissonIntegral (I * (τ : ℂ)) x) := by
  apply continuous_of_dominated (bound := fun u : ℝ => (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))
  · intro τ
    exact (integrable_integrand (ν := I * (τ : ℂ)) (by norm_num) x).aestronglyMeasurable
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_integrand, norm_weight _ hu]
    norm_num
  · simpa only [IntegrableOn, zero_re, zero_sub] using integrable_weight_norm (ν := 0) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply Continuous.const_mul
    exact (by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ) - 1 / 2)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (one_sub_sq_pos hu).ne'))

theorem continuous_J_imaginary {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => J (I * (τ : ℂ)) x) := by
  have hc : Continuous (fun τ : ℝ => ((x / 2 : ℝ) : ℂ) ^ (I * (τ : ℂ))) :=
    (by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ))).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (show x / 2 ≠ 0 by positivity)))
  have hg : Continuous (fun τ : ℝ => (Complex.Gamma (I * (τ : ℂ) + 1 / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  convert ((hc.mul hg).div_const (Real.sqrt Real.pi : ℂ)).mul
    (continuous_poissonIntegral_imaginary x) using 1
  funext τ
  simp only [Pi.mul_apply, J, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual cosh-normalized kernel is integrable against a first weighted L1 test. -/
theorem integrable_cosh_kernel (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => J (I * (2 * t : ℝ)) x /
      (Real.cosh (Real.pi * t) : ℂ) * (t : ℂ) * h t) := by
  have hc : Continuous (fun t : ℝ => J (I * (2 * t : ℝ)) x /
      (Real.cosh (Real.pi * t) : ℂ) * (t : ℂ) * h t) := by
    apply Continuous.mul _ hh
    apply Continuous.mul _ Complex.continuous_ofReal
    exact ((continuous_J_imaginary hx).comp (by fun_prop)).div
      (by fun_prop) (fun t => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  apply (hm.const_mul (Real.sqrt 2)).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt 2 * (1 + |t|) * ‖h t‖ := by
      gcongr
      · exact norm_J_two_imaginary_div_cosh_le t hx
      · linarith [abs_nonneg t]
    _ = _ := by ring

end DirichletWeylBound.BesselJ
