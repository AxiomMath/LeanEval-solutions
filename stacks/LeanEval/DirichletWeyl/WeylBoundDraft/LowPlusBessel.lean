module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusBesselTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaVerticalShift

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LowPlusBessel

open Complex MeasureTheory Filter Set
open scoped Topology
local notation "conj" => starRingEnd ℂ

lemma log_weight_bound {b δ a r : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hr : a ≤ r) :
    |Real.log b| * b ^ (r - 1 / 2) ≤ δ⁻¹ * b ^ (a - 1 / 2 - δ) := by
  have hl := Real.log_le_rpow_div (x := b⁻¹) (by positivity) hδ
  rw [Real.log_inv, ← Real.rpow_neg_eq_inv_rpow] at hl
  rw [abs_of_nonpos (Real.log_nonpos hb.le hb1)]
  calc
    _ ≤ (b ^ (-δ) / δ) * b ^ (a - 1 / 2) := by
      exact mul_le_mul hl (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith))
        (Real.rpow_nonneg hb.le _) (by positivity)
    _ = _ := by
      rw [div_eq_mul_inv]
      calc
        _ = δ⁻¹ * (b ^ (-δ) * b ^ (a - 1 / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hb]; congr 2; ring

lemma hasDerivAt_integrand_order (ν : ℂ) (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun μ : ℂ => BesselJ.integrand μ x u)
      ((Real.log (1 - u ^ 2) : ℂ) * BesselJ.integrand ν x u) ν := by
  have hn := Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'
  have h := ((hasDerivAt_id ν).sub_const (1 / 2)).const_cpow (Or.inl hn)
  have hh := h.const_mul (Complex.exp (I * (x : ℂ) * (u : ℂ)))
  refine HasDerivAt.congr_deriv hh ?_
  simp only [BesselJ.integrand, BesselJ.weight, id_eq, ← Complex.ofReal_log (BesselJ.one_sub_sq_pos hu).le]
  ring

lemma norm_order_derivative_le {a δ : ℝ} (hδ : 0 < δ) {ν : ℂ} (hν : a ≤ ν.re)
    (x : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖(Real.log (1 - u ^ 2) : ℂ) * BesselJ.integrand ν x u‖ ≤
      δ⁻¹ * (1 - u ^ 2) ^ (a - 1 / 2 - δ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, BesselJ.norm_integrand, BesselJ.norm_weight _ hu]
  exact log_weight_bound (BesselJ.one_sub_sq_pos hu) (by nlinarith [sq_nonneg u]) hδ hν

/-- The logarithmic endpoint singularities are controlled by a smaller integrable power. -/
theorem hasDerivAt_poissonIntegral_order {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (x : ℝ) :
    HasDerivAt (fun μ : ℂ => BesselJ.poissonIntegral μ x)
      (∫ u in Ioo (-1 : ℝ) 1, (Real.log (1 - u ^ 2) : ℂ) * BesselJ.integrand ν x u) ν := by
  let δ : ℝ := (ν.re + 1 / 2) / 4
  let a : ℝ := ν.re - δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have ha : -(1 / 2 : ℝ) < a - δ := by dsimp [a, δ]; linarith
  have hn : {μ : ℂ | a < μ.re} ∈ 𝓝 ν :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [a]; linarith)
  have hm : ∀ᶠ μ in 𝓝 ν, AEStronglyMeasurable (BesselJ.integrand μ x)
      (volume.restrict (Ioo (-1) 1)) := by
    filter_upwards [hn] with μ hμ
    exact (BesselJ.integrable_integrand (ν := μ) (by change a < μ.re at hμ; linarith) x).aestronglyMeasurable
  have hm' : AEStronglyMeasurable
      (fun u : ℝ => (Real.log (1 - u ^ 2) : ℂ) * BesselJ.integrand ν x u)
      (volume.restrict (Ioo (-1) 1)) := by
    have hl : Measurable (fun u : ℝ => (Real.log (1 - u ^ 2) : ℂ)) := by fun_prop
    exact hl.aestronglyMeasurable.mul (BesselJ.integrable_integrand hν x).aestronglyMeasurable
  have hb : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ μ ∈ {μ : ℂ | a < μ.re},
      ‖(Real.log (1 - u ^ 2) : ℂ) * BesselJ.integrand μ x u‖ ≤
        δ⁻¹ * (1 - u ^ 2) ^ (a - 1 / 2 - δ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    intro μ hμ
    exact norm_order_derivative_le hδ (le_of_lt hμ) x hu
  have hi : IntegrableOn (fun u : ℝ => δ⁻¹ * (1 - u ^ 2) ^ (a - 1 / 2 - δ)) (Ioo (-1) 1) := by
    have h := (BesselJ.integrable_weight_norm (ν := ((a - δ : ℝ) : ℂ)) (by simpa using ha)).const_mul δ⁻¹
    simpa only [IntegrableOn, Complex.ofReal_re, show a - δ - 1 / 2 = a - 1 / 2 - δ by ring] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm (BesselJ.integrable_integrand hν x)
    hm' hb hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact fun μ _ => hasDerivAt_integrand_order μ x hu)).2

/-- Genuine holomorphy in Bessel order throughout the Poisson half-plane. -/
theorem differentiableAt_J_order {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℂ (fun μ : ℂ => BesselJ.J μ x) ν := by
  have hc : Differentiable ℂ (fun μ : ℂ => ((x / 2 : ℝ) : ℂ) ^ μ) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (show x / 2 ≠ 0 by positivity)))
  have hg : Differentiable ℂ (fun μ : ℂ => (Complex.Gamma (μ + 1 / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (by fun_prop)
  have hh := (((hc ν).mul (hg ν)).div_const (Real.sqrt Real.pi : ℂ)).mul
    (hasDerivAt_poissonIntegral_order hν x).differentiableAt
  refine hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun μ => ?_)
  simp only [BesselJ.J, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
  ring

theorem analyticOnNhd_J_order {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (fun ν => BesselJ.J ν x) {ν : ℂ | -(1 / 2 : ℝ) < ν.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  exact fun ν hν => (differentiableAt_J_order hν hx).differentiableWithinAt

/-- The removable continuation of (1/4-w²)/cos(pi*w). -/
noncomputable def canceledRatio (w : ℂ) : ℂ :=
  Complex.Gamma (3 / 2 + w) * Complex.Gamma (3 / 2 - w) / (Real.pi : ℂ)

lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro m hm
  have hh := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at hh
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

lemma differentiableAt_canceledRatio {w : ℂ} (hw : |w.re| < 3 / 2) :
    DifferentiableAt ℂ canceledRatio w := by
  have hl : 0 < (3 / 2 + w).re := by norm_num; linarith [(abs_lt.mp hw).1]
  have hr : 0 < (3 / 2 - w).re := by norm_num; linarith [(abs_lt.mp hw).2]
  exact (((differentiableAt_Gamma_of_re_pos hl).comp w (by fun_prop)).mul
    ((differentiableAt_Gamma_of_re_pos hr).comp w (by fun_prop))).div_const (Real.pi : ℂ)

lemma canceledRatio_eq {w : ℂ} (hw1 : 1 / 2 + w ≠ 0) (hw2 : 1 / 2 - w ≠ 0) :
    canceledRatio w = (1 / 4 - w ^ 2) / Complex.cos ((Real.pi : ℂ) * w) := by
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2 + w)) = Complex.cos ((Real.pi : ℂ) * w) := by
    rw [show (Real.pi : ℂ) * (1 / 2 + w) = (Real.pi : ℂ) / 2 + (Real.pi : ℂ) * w by ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
    ring
  have hr := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + w)
  rw [show 1 - (1 / 2 + w) = 1 / 2 - w by ring, hsin] at hr
  rw [canceledRatio, show 3 / 2 + w = (1 / 2 + w) + 1 by ring,
    show 3 / 2 - w = (1 / 2 - w) + 1 by ring,
    Complex.Gamma_add_one _ hw1, Complex.Gamma_add_one _ hw2]
  calc
    _ = ((1 / 2 + w) * (1 / 2 - w)) *
      (Complex.Gamma (1 / 2 + w) * Complex.Gamma (1 / 2 - w)) / (Real.pi : ℂ) := by ring
    _ = _ := by rw [hr]; field_simp; ring

lemma canceledRatio_half : canceledRatio (1 / 2) = 1 / (Real.pi : ℂ) := by
  norm_num [canceledRatio, Complex.Gamma_add_one, Complex.Gamma_one]

/-- Holomorphic regularization of the low test divided by cosh, in rotated coordinates t=-iw. -/
noncomputable def rotatedKernel (T x : ℝ) (w : ℂ) : ℂ :=
  BesselJ.J (2 * w) x * (-I * w) * Complex.exp ((w / (T : ℂ)) ^ 2) * canceledRatio w / (T : ℂ) ^ 2

lemma differentiableOn_rotatedKernel {T x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (rotatedKernel T x) {w : ℂ | w.re ∈ Icc 0 (1 / 2)} := by
  intro w hw
  have hj := (differentiableAt_J_order (ν := 2 * w) (by norm_num; linarith [hw.1]) hx).comp w
    (show DifferentiableAt ℂ (fun z : ℂ => 2 * z) w by fun_prop)
  have hq := differentiableAt_canceledRatio (w := w) (by rw [abs_of_nonneg hw.1]; linarith [hw.2])
  exact ((((hj.mul (by fun_prop)).mul (by fun_prop)).mul hq).div_const _).differentiableWithinAt

lemma rotatedKernel_eq (T x : ℝ) {w : ℂ} (hw1 : 1 / 2 + w ≠ 0) (hw2 : 1 / 2 - w ≠ 0) :
    rotatedKernel T x w = BesselJ.J (I * (2 * (-I * w))) x /
      Complex.cosh ((Real.pi : ℂ) * (-I * w)) * (-I * w) * SpectralTest.lowTest T (-I * w) := by
  have hi : I * (2 * (-I * w)) = 2 * w := by ring_nf; simp
  have hc : Complex.cosh ((Real.pi : ℂ) * (-I * w)) = Complex.cos ((Real.pi : ℂ) * w) := by
    rw [show (Real.pi : ℂ) * (-I * w) = -((Real.pi : ℂ) * w) * I by ring,
      Complex.cosh_mul_I, Complex.cos_neg]
  rw [hi, hc, rotatedKernel, canceledRatio_eq hw1 hw2, SpectralTest.lowTest]
  have he : -((-I * w) / (T : ℂ)) ^ 2 = (w / (T : ℂ)) ^ 2 := by ring_nf; simp
  rw [he]
  have hp : (-I * w) ^ 2 + 1 / 4 = 1 / 4 - w ^ 2 := by ring_nf; simp [sub_eq_add_neg]
  rw [hp]
  ring

lemma norm_poissonIntegral_le_pi {ν : ℂ} (hν : 0 ≤ ν.re) (x : ℝ) :
    ‖BesselJ.poissonIntegral ν x‖ ≤ Real.pi := by
  have hb := norm_integral_le_of_norm_le
    (BesselJ.integrable_weight_norm (ν := 0) (by norm_num))
    (show ∀ᵐ u ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖BesselJ.integrand ν x u‖ ≤ (1 - u ^ 2) ^ ((0 : ℂ).re - 1 / 2) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [BesselJ.norm_integrand, BesselJ.norm_weight _ hu]
      apply Real.rpow_le_rpow_of_exponent_ge (BesselJ.one_sub_sq_pos hu)
        (by nlinarith [sq_nonneg u])
      simpa using hν)
  simpa only [BesselJ.poissonIntegral, zero_re, zero_sub, BesselJ.integral_weight_half] using hb

lemma half_add_imaginary_ne_zero (τ : ℝ) : (1 / 2 : ℂ) + I * (τ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

/-- The shifted-order estimate retains the denominator needed to cancel the spectral factor. -/
theorem norm_J_one_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖BesselJ.J (1 + I * (τ : ℂ)) x‖ ≤
      (x / 2) * Real.sqrt (Real.cosh (Real.pi * τ)) / ‖(1 / 2 : ℂ) + I * (τ : ℂ)‖ := by
  have hi := norm_poissonIntegral_le_pi (ν := 1 + I * (τ : ℂ)) (by norm_num) x
  have hg : Complex.Gamma ((1 + I * (τ : ℂ)) + 1 / 2) =
      ((1 / 2 : ℂ) + I * (τ : ℂ)) * Complex.Gamma ((1 / 2 : ℂ) + I * (τ : ℂ)) := by
    rw [show (1 + I * (τ : ℂ)) + 1 / 2 = ((1 / 2 : ℂ) + I * (τ : ℂ)) + 1 by ring]
    exact Complex.Gamma_add_one _ (half_add_imaginary_ne_zero τ)
  rw [BesselJ.J, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hg,
    norm_mul, BesselJ.norm_Gamma_half_imaginary]
  have hn : 0 < ‖(1 / 2 : ℂ) + I * (τ : ℂ)‖ := norm_pos_iff.mpr (half_add_imaginary_ne_zero τ)
  simp only [add_re, one_re, mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, mul_zero,
    sub_self, add_zero, Real.rpow_one]
  calc
    _ ≤ (x / 2) / (Real.sqrt Real.pi *
        (‖(1 / 2 : ℂ) + I * (τ : ℂ)‖ * (Real.sqrt Real.pi / Real.sqrt (Real.cosh (Real.pi * τ))))) * Real.pi := by
      gcongr
    _ = _ := by
      have hp := Real.sq_sqrt Real.pi_pos.le
      have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi * τ))
      have hpi := Real.sqrt_pos.mpr Real.pi_pos
      field_simp
      rw [hp]

lemma norm_half_add_imaginary_le_double (u : ℝ) :
    ‖(1 / 2 : ℂ) + (u : ℂ) * I‖ ≤ ‖(1 / 2 : ℂ) + I * ((2 * u : ℝ) : ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply]
  norm_num
  nlinarith [sq_nonneg u]

lemma cosh_mul_abs_le (u : ℝ) :
    Real.cosh (Real.pi * u) * |u| ≤ (1 + |u|) * |Real.sinh (Real.pi * u)| := by
  have habs : |Real.sinh (Real.pi * u)| = Real.sinh (Real.pi * |u|) := by
    rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  rw [habs, ← Real.cosh_abs (Real.pi * u), abs_mul, abs_of_pos Real.pi_pos]
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ Real.pi * |u| by positivity)
  have hp : |u| ≤ Real.pi * |u| := by nlinarith [Real.two_le_pi, abs_nonneg u]
  have he : Real.exp (-(Real.pi * |u|)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : Real.cosh (Real.pi * |u|) = Real.sinh (Real.pi * |u|) + Real.exp (-(Real.pi * |u|)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [hc]
  nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg u)]

lemma norm_canceledRatio_half_line {u : ℝ} (hu : u ≠ 0) :
    ‖canceledRatio ((1 / 2 : ℂ) + (u : ℂ) * I)‖ =
      |u| * ‖1 + (u : ℂ) * I‖ / |Real.sinh (Real.pi * u)| := by
  have h1 : (1 / 2 : ℂ) + ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2 : (1 / 2 : ℂ) - ((1 / 2 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; norm_num at this; exact hu this
  rw [canceledRatio_eq h1 h2]
  have hn : (1 / 4 : ℂ) - ((1 / 2 : ℂ) + (u : ℂ) * I) ^ 2 =
      (-(u : ℂ) * I) * (1 + (u : ℂ) * I) := by ring
  have hc : Complex.cos ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (u : ℂ) * I)) =
      -((Real.sinh (Real.pi * u) : ℝ) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) + (u : ℂ) * I) =
      (Real.pi : ℂ) / 2 + ((Real.pi * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_add_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp only [zero_mul, one_mul, zero_sub, Complex.ofReal_sinh, neg_mul]
  rw [hn, hc]
  simp only [norm_div, norm_mul, norm_neg, norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]

lemma sqrt_cosh_two_le (u : ℝ) :
    Real.sqrt (Real.cosh (Real.pi * (2 * u))) ≤ 2 * Real.cosh (Real.pi * u) := by
  have he : Real.cosh (Real.pi * (2 * u)) ≤ 2 * Real.cosh (Real.pi * u) ^ 2 := by
    rw [show Real.pi * (2 * u) = 2 * (Real.pi * u) by ring, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * u)]
  have hs : Real.sqrt 2 ≤ (2 : ℝ) := by norm_num
  calc
    _ ≤ Real.sqrt (2 * Real.cosh (Real.pi * u) ^ 2) := Real.sqrt_le_sqrt he
    _ = Real.sqrt 2 * Real.cosh (Real.pi * u) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.cosh_pos _).le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.cosh_pos _).le

/-- The exponential order growth cancels on the shifted line, including its removable point. -/
theorem norm_canceledRatio_half_mul_sqrt_le (u : ℝ) :
    ‖canceledRatio ((1 / 2 : ℂ) + (u : ℂ) * I)‖ *
      Real.sqrt (Real.cosh (Real.pi * (2 * u))) ≤ 2 * (1 + |u|) ^ 2 := by
  by_cases hu : u = 0
  · subst u
    simp only [Complex.ofReal_zero, zero_mul, add_zero, canceledRatio_half, norm_div,
      norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Real.cosh_zero, Real.sqrt_one, mul_one, mul_zero, abs_zero, one_pow]
    have hp := Real.two_le_pi
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  · have hs : 0 < |Real.sinh (Real.pi * u)| := abs_pos.mpr (by
      rw [ne_eq, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hu)
    have hn : ‖1 + (u : ℂ) * I‖ ≤ 1 + |u| := by
      simpa only [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using norm_add_le (1 : ℂ) ((u : ℂ) * I)
    rw [norm_canceledRatio_half_line hu]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ |u| * (1 + |u|) * (2 * Real.cosh (Real.pi * u)) := by
        gcongr
        exact sqrt_cosh_two_le u
      _ = 2 * (1 + |u|) * (Real.cosh (Real.pi * u) * |u|) := by ring
      _ ≤ 2 * (1 + |u|) * ((1 + |u|) * |Real.sinh (Real.pi * u)|) := by
        exact mul_le_mul_of_nonneg_left (cosh_mul_abs_le u) (by positivity)
      _ = _ := by ring

lemma norm_rotated_gaussian (T c u : ℝ) :
    ‖Complex.exp ((((c : ℂ) + (u : ℂ) * I) / (T : ℂ)) ^ 2)‖ =
      Real.exp ((c / T) ^ 2 - (u / T) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma norm_rotatedKernel_half_le {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) (u : ℝ) :
    ‖rotatedKernel T x ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤
      (Real.exp (1 / 4) * x / T ^ 2) * (Real.exp (-(u / T) ^ 2) * (1 + |u|) ^ 2) := by
  have hT0 : 0 < T := by linarith
  let w : ℂ := (1 / 2 : ℂ) + (u : ℂ) * I
  have hj : ‖BesselJ.J (2 * w) x‖ * ‖w‖ ≤
      (x / 2) * Real.sqrt (Real.cosh (Real.pi * (2 * u))) := by
    have he : 2 * w = 1 + I * ((2 * u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
    rw [he]
    calc
      _ ≤ ((x / 2) * Real.sqrt (Real.cosh (Real.pi * (2 * u))) /
          ‖(1 / 2 : ℂ) + I * ((2 * u : ℝ) : ℂ)‖) *
          ‖(1 / 2 : ℂ) + I * ((2 * u : ℝ) : ℂ)‖ := by
        apply mul_le_mul (norm_J_one_imaginary_le (2 * u) hx)
          (norm_half_add_imaginary_le_double u) (norm_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (half_add_imaginary_ne_zero (2 * u)))
  have hq := norm_canceledRatio_half_mul_sqrt_le u
  have he : Real.exp (((1 / 2) / T) ^ 2 - (u / T) ^ 2) ≤
      Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd : 0 ≤ (1 / 2 : ℝ) / T := by positivity
    have hd' : (1 / 2 : ℝ) / T ≤ 1 / 2 := (div_le_iff₀ hT0).mpr (by linarith)
    nlinarith
  change ‖rotatedKernel T x w‖ ≤ _
  rw [rotatedKernel, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_neg, norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have he' : ‖Complex.exp ((w / (T : ℂ)) ^ 2)‖ ≤
      Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2) := by
    dsimp [w]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_rotated_gaussian]
    exact he
  calc
    _ = (‖BesselJ.J (2 * w) x‖ * ‖w‖ * ‖canceledRatio w‖) *
        ‖Complex.exp ((w / (T : ℂ)) ^ 2)‖ / T ^ 2 := by ring
    _ ≤ ((x / 2) * (‖canceledRatio w‖ * Real.sqrt (Real.cosh (Real.pi * (2 * u))))) *
        (Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2)) / T ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg T)
      apply mul_le_mul _ he' (norm_nonneg _) (by positivity)
      calc
        _ ≤ ((x / 2) * Real.sqrt (Real.cosh (Real.pi * (2 * u)))) * ‖canceledRatio w‖ :=
          mul_le_mul_of_nonneg_right hj (norm_nonneg _)
        _ = _ := by ring
    _ ≤ ((x / 2) * (2 * (1 + |u|) ^ 2)) *
        (Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2)) / T ^ 2 := by gcongr
    _ = _ := by ring

lemma integrable_gaussian_height_sq :
    Integrable (fun v : ℝ => Real.exp (-v ^ 2) * (1 + |v|) ^ 2) := by
  have h0 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 0
  have h1 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 1
  have h2 := SpectralTest.integrable_abs_pow_gaussian (a := 1) zero_lt_one 2
  refine ((h0.add (h1.const_mul 2)).add h2).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, pow_zero, pow_one, one_mul]
  ring_nf

/-- The shifted line has a universal x*T bound, independently of the contour identity. -/
theorem exists_half_line_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x →
    Integrable (fun u : ℝ => rotatedKernel T x ((1 / 2 : ℂ) + (u : ℂ) * I)) ∧
    ‖VerticalContour.verticalIntegral (rotatedKernel T x) (1 / 2)‖ ≤ C * x * T := by
  let M : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2) * (1 + |v|) ^ 2
  refine ⟨4 * Real.exp (1 / 4) * (|M| + 1), by positivity, ?_⟩
  intro T x hT hx
  have hT0 : 0 < T := by linarith
  obtain ⟨hi, hm⟩ := SpectralTestMoments.affine_weighted_integral
    (fun v : ℝ => Real.exp (-v ^ 2)) (by fun_prop) (fun _ => (Real.exp_pos _).le)
    integrable_gaussian_height_sq hT0 0 2 (by norm_num) (by norm_num)
  simp only [sub_zero, abs_zero, add_zero, Real.rpow_two] at hi hm
  have hc : Continuous (fun u : ℝ => rotatedKernel T x ((1 / 2 : ℂ) + (u : ℂ) * I)) := by
    apply (differentiableOn_rotatedKernel hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  have hbound := norm_rotatedKernel_half_le hT hx
  have hint : Integrable (fun u : ℝ => rotatedKernel T x ((1 / 2 : ℂ) + (u : ℂ) * I)) :=
    (hi.const_mul (Real.exp (1 / 4) * x / T ^ 2)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  have hM : 0 ≤ M := integral_nonneg (fun _ => by positivity)
  simp only [VerticalContour.verticalIntegral, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ ≤ ∫ u : ℝ, (Real.exp (1 / 4) * x / T ^ 2) *
        (Real.exp (-(u / T) ^ 2) * (1 + |u|) ^ 2) :=
      norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall hbound)
    _ = (Real.exp (1 / 4) * x / T ^ 2) * ∫ u : ℝ,
        Real.exp (-(u / T) ^ 2) * (1 + |u|) ^ 2 := integral_const_mul _ _
    _ ≤ (Real.exp (1 / 4) * x / T ^ 2) * (T * (1 + T) ^ 2 * M) := by gcongr
    _ ≤ (Real.exp (1 / 4) * x / T ^ 2) * (T * (2 * T) ^ 2 * (|M| + 1)) := by
      gcongr
      · linarith
      · exact (le_abs_self M).trans (by linarith)
    _ = 4 * Real.exp (1 / 4) * (|M| + 1) * x * T := by field_simp; ring

lemma exists_gamma_strip_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ (a u : ℝ), a ∈ Icc (1 / 2 : ℝ) 2 →
    ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖ ≤ M * Real.exp (12 * |u|) ∧
    ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖⁻¹ ≤ M * Real.exp (12 * |u|) := by
  have hc : ContinuousOn (fun a : ℝ => Complex.Gamma (a : ℂ)) (Icc (1 / 2 : ℝ) 2) := by
    intro a ha
    exact ((differentiableAt_Gamma_of_re_pos (by simpa using (show 0 < a by linarith [ha.1]))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hci : Continuous (fun a : ℝ => (Complex.Gamma (a : ℂ))⁻¹) := by
    simpa only [one_div, Function.comp_def] using Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hci.continuousOn
  refine ⟨max 1 (max A B), le_max_left _ _, ?_⟩
  intro a u ha
  have hM0 : 0 < max 1 (max A B) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha0 : 0 < a := by linarith [ha.1]
  have hGa : 0 < ‖Complex.Gamma (a : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hGu : 0 < ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hA' : ‖Complex.Gamma (a : ℂ)‖ ≤ max 1 (max A B) :=
    (hA a ha).trans ((le_max_left A B).trans (le_max_right _ _))
  have hB' : ‖Complex.Gamma (a : ℂ)‖⁻¹ ≤ max 1 (max A B) := by
    simpa only [norm_inv] using (hB a ha).trans ((le_max_right A B).trans (le_max_right 1 _))
  constructor
  · have h := Submission.GammaVerticalShift.Gamma_vertical_shift (a := a) (by linarith [ha.1]) 0 u
    simp only [zero_add, Complex.ofReal_zero, mul_zero, add_zero] at h
    nlinarith [Real.exp_pos (12 * |u|)]
  · have h := Submission.GammaVerticalShift.Gamma_vertical_shift (a := a) (by linarith [ha.1]) u (-u)
    simp only [add_neg_cancel, Complex.ofReal_zero, mul_zero, add_zero, abs_neg] at h
    calc
      _ ≤ Real.exp (12 * |u|) * ‖Complex.Gamma (a : ℂ)‖⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div]
        exact (div_le_div_iff₀ hGu hGa).mpr (by simpa only [one_mul] using h)
      _ ≤ _ := by nlinarith [Real.exp_pos (12 * |u|)]

lemma half_power_le {x c : ℝ} (hx : 0 < x) (hc : c ∈ Icc 0 (1 / 2 : ℝ)) :
    (x / 2) ^ (2 * c) ≤ 1 + x := by
  by_cases h : x / 2 ≤ 1
  · exact (Real.rpow_le_one (by positivity) h (by linarith [hc.1])).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le (by linarith) (by linarith [hc.2])).trans (by linarith)

lemma norm_J_strip_le {M : ℝ} (hM : 1 ≤ M)
    (hΓ : ∀ a u : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖⁻¹ ≤ M * Real.exp (12 * |u|))
    {x c : ℝ} (hx : 0 < x) (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (u : ℝ) :
    ‖BesselJ.J (2 * ((c : ℂ) + (u : ℂ) * I)) x‖ ≤
      ((1 + x) * M * Real.pi / Real.sqrt Real.pi) * Real.exp (24 * |u|) := by
  have hΓ' := hΓ (2 * c + 1 / 2) (2 * u) (by constructor <;> linarith [hc.1, hc.2])
  have he : 2 * ((c : ℂ) + (u : ℂ) * I) + 1 / 2 =
      ((2 * c + 1 / 2 : ℝ) : ℂ) + I * ((2 * u : ℝ) : ℂ) := by push_cast; ring
  have hi := norm_poissonIntegral_le_pi (ν := 2 * ((c : ℂ) + (u : ℂ) * I)) (by simp; linarith [hc.1]) x
  rw [BesselJ.J, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), he]
  have hre : (2 * ((c : ℂ) + (u : ℂ) * I)).re = 2 * c := by simp
  rw [hre]
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hΓ'
  rw [show 12 * (2 * |u|) = 24 * |u| by ring] at hΓ'
  calc
    _ = ((x / 2) ^ (2 * c) * ‖Complex.Gamma (((2 * c + 1 / 2 : ℝ) : ℂ) + I * ((2 * u : ℝ) : ℂ))‖⁻¹ /
        Real.sqrt Real.pi) * ‖BesselJ.poissonIntegral (2 * ((c : ℂ) + (u : ℂ) * I)) x‖ := by ring
    _ ≤ ((1 + x) * (M * Real.exp (24 * |u|)) / Real.sqrt Real.pi) * Real.pi := by
      gcongr
      exact half_power_le hx hc
    _ = _ := by ring

lemma norm_canceledRatio_strip_le {M : ℝ} (hM : 1 ≤ M)
    (hΓ : ∀ a u : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 →
      ‖Complex.Gamma ((a : ℂ) + I * (u : ℂ))‖ ≤ M * Real.exp (12 * |u|))
    {c : ℝ} (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (u : ℝ) :
    ‖canceledRatio ((c : ℂ) + (u : ℂ) * I)‖ ≤
      M ^ 2 / Real.pi * Real.exp (24 * |u|) := by
  have hp := hΓ (3 / 2 + c) u (by constructor <;> linarith [hc.1, hc.2])
  have hm := hΓ (3 / 2 - c) (-u) (by constructor <;> linarith [hc.1, hc.2])
  simp only [abs_neg] at hm
  rw [canceledRatio, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have he1 : (3 / 2 : ℂ) + ((c : ℂ) + (u : ℂ) * I) = ((3 / 2 + c : ℝ) : ℂ) + I * (u : ℂ) := by push_cast; ring
  have he2 : (3 / 2 : ℂ) - ((c : ℂ) + (u : ℂ) * I) = ((3 / 2 - c : ℝ) : ℂ) + I * ((-u : ℝ) : ℂ) := by push_cast; ring
  rw [he1, he2]
  calc
    _ ≤ (M * Real.exp (12 * |u|)) * (M * Real.exp (12 * |u|)) / Real.pi := by gcongr
    _ = _ := by rw [show 24 * |u| = 12 * |u| + 12 * |u| by ring, Real.exp_add]; ring

lemma norm_rotated_gaussian_le {T c : ℝ} (hT : 1 ≤ T) (hc : c ∈ Icc 0 (1 / 2 : ℝ)) (u : ℝ) :
    ‖Complex.exp ((((c : ℂ) + (u : ℂ) * I) / (T : ℂ)) ^ 2)‖ ≤
      Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2) := by
  have hT0 : 0 < T := by linarith
  rw [norm_rotated_gaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ c / T := div_nonneg hc.1 hT0.le
  have hd' : c / T ≤ 1 / 2 := (div_le_iff₀ hT0).mpr (by nlinarith [hc.2])
  nlinarith

lemma exists_strip_exponential_bound {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ,
      ‖rotatedKernel T x ((c : ℂ) + (u : ℂ) * I)‖ ≤
        A * (1 + |u|) * Real.exp (48 * |u| - (u / T) ^ 2) := by
  obtain ⟨M, hM, hΓ⟩ := exists_gamma_strip_bound
  let A : ℝ := ((1 + x) * M * Real.pi / Real.sqrt Real.pi) * (M ^ 2 / Real.pi) * Real.exp (1 / 4) / T ^ 2
  have hT0 : 0 < T := by linarith
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro c hc u
  have hj := norm_J_strip_le hM (fun a u ha => (hΓ a u ha).2) hx hc u
  have hq := norm_canceledRatio_strip_le hM (fun a u ha => (hΓ a u ha).1) hc u
  have he := norm_rotated_gaussian_le hT hc u
  have hw : ‖(c : ℂ) + (u : ℂ) * I‖ ≤ 1 + |u| := by
    have hh := norm_add_le (c : ℂ) ((u : ℂ) * I)
    simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1] at hh
    linarith [hc.2]
  rw [rotatedKernel, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_neg, norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((((1 + x) * M * Real.pi / Real.sqrt Real.pi) * Real.exp (24 * |u|)) *
        (1 + |u|) * (Real.exp (1 / 4) * Real.exp (-(u / T) ^ 2)) *
        (M ^ 2 / Real.pi * Real.exp (24 * |u|))) / T ^ 2 := by gcongr
    _ = _ := by
      dsimp [A]
      rw [show 48 * |u| - (u / T) ^ 2 = 24 * |u| + (24 * |u| + (-(u / T) ^ 2)) by ring,
        Real.exp_add, Real.exp_add]
      ring

lemma height_exp_gaussian_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    (1 + |u|) * Real.exp (48 * |u| - (u / T) ^ 2) ≤
      Real.exp ((49 * T) ^ 2) * Real.exp (-(1 / (2 * T ^ 2)) * u ^ 2) := by
  have hh : 1 + |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
  calc
    _ ≤ Real.exp |u| * Real.exp (48 * |u| - (u / T) ^ 2) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := sq_nonneg (|u| / T - 49 * T)
      have he1 : (|u| / T) ^ 2 = (u / T) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      have he2 : (|u| / T) * (49 * T) = 49 * |u| := by field_simp
      have he3 : (1 / (2 * T ^ 2)) * u ^ 2 = (u / T) ^ 2 / 2 := by ring
      rw [neg_mul, he3]
      nlinarith [sq_nonneg (49 * T)]

/-- A genuine integrable strip majorant also vanishes along both ends of the horizontal contours. -/
theorem exists_strip_gaussian_majorant {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0 : ℝ) (1 / 2), ∀ u : ℝ,
        ‖rotatedKernel T x ((c : ℂ) + (u : ℂ) * I)‖ ≤ g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨A, hA, hbound⟩ := exists_strip_exponential_bound hT hx
  have hT0 : 0 < T := by linarith
  let g : ℝ → ℝ := fun u => (A * Real.exp ((49 * T) ^ 2)) * Real.exp (-(1 / (2 * T ^ 2)) * u ^ 2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * T ^ 2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < 1 / (2 * T ^ 2)) 0
    simp only [Real.rpow_zero, one_mul] at h
    simpa only [mul_zero] using h.const_mul (A * Real.exp ((49 * T) ^ 2))
  refine ⟨g, hg, ?_, hl.mono_left ?_, hl.mono_left ?_⟩
  · intro c hc u
    calc
      _ ≤ A * ((1 + |u|) * Real.exp (48 * |u| - (u / T) ^ 2)) := by
        simpa only [mul_assoc] using hbound c hc u
      _ ≤ A * (Real.exp ((49 * T) ^ 2) * Real.exp (-(1 / (2 * T ^ 2)) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (height_exp_gaussian_le hT0 u) hA.le
      _ = g u := by dsimp [g]; ring
  · exact atTop_le_cocompact
  · exact atBot_le_cocompact

/-- Cauchy's theorem on expanding rectangles shifts the actual regularized kernel. -/
theorem verticalIntegral_zero_eq_half {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    VerticalContour.verticalIntegral (rotatedKernel T x) 0 =
      VerticalContour.verticalIntegral (rotatedKernel T x) (1 / 2) := by
  obtain ⟨g, hg, hb, ht, hbot⟩ := exists_strip_gaussian_majorant hT hx
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using differentiableOn_rotatedKernel hx
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hb

lemma rotatedKernel_zero (T x u : ℝ) :
    rotatedKernel T x ((0 : ℂ) + (u : ℂ) * I) =
      PlusBesselTransform.kernel (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x u := by
  have h1 : (1 / 2 : ℂ) + ((0 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h2 : (1 / 2 : ℂ) - ((0 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  rw [rotatedKernel_eq T x h1 h2]
  have he : -I * ((0 : ℂ) + (u : ℂ) * I) = (u : ℂ) := by ring_nf; simp
  rw [he, PlusBesselTransform.kernel]
  congr 2
  push_cast
  rfl

/-- Exact actual-transform contour identity, with no omitted endpoint or horizontal-boundary term. -/
theorem transform_eq_half_line {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x) :
    PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x =
      (2 * I) * VerticalContour.verticalIntegral (rotatedKernel T x) (1 / 2) := by
  rw [← verticalIntegral_zero_eq_half hT hx, PlusBesselTransform.transform, VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero, rotatedKernel_zero]

/-- The actual low Gaussian plus transform has the small-x bound required by Annals Lemma10.2. -/
theorem exists_low_plus_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x →
    ‖PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) x‖ ≤ C * x * T := by
  obtain ⟨C, hC, h⟩ := exists_half_line_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T x hT hx
  rw [transform_eq_half_line hT hx, norm_mul]
  have hn : ‖(2 : ℂ) * I‖ = 2 := by simp
  rw [hn]
  calc
    _ ≤ 2 * (C * x * T) := mul_le_mul_of_nonneg_left (h T x hT hx).2 (by norm_num)
    _ = _ := by ring

end DirichletWeylBound.LowPlusBessel
