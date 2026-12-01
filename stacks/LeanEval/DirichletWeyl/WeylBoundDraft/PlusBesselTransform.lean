module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTestMoments

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PlusBesselTransform

open Complex MeasureTheory Filter Set
open scoped Topology
local notation "conj" => starRingEnd ℂ

/-- The actual integrand from Annals (2.9). -/
noncomputable def kernel (h : ℝ → ℂ) (x t : ℝ) : ℂ :=
  BesselJ.J (I * (2 * t : ℝ)) x / (Real.cosh (Real.pi * t) : ℂ) * (t : ℂ) * h t

/-- The plus Bessel transform with the paper's positive 2i normalization. -/
noncomputable def transform (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * I) * ∫ t : ℝ, kernel h x t

lemma norm_kernel_le (h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖kernel h x t‖ ≤ Real.sqrt 2 * (‖h t‖ * |t|) := by
  rw [kernel, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ Real.sqrt 2 * |t| * ‖h t‖ := by
      gcongr
      exact BesselJ.norm_J_two_imaginary_div_cosh_le t hx
    _ = _ := by ring

lemma integrable_abs_test (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) :
    Integrable (fun t : ℝ => ‖h t‖ * |t|) := by
  apply hm.mono' (hh.norm.mul continuous_abs).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖‖h t‖ * |t|‖ ≤ ‖h t‖ * (1 + |t|)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem integrable_kernel (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) {x : ℝ} (hx : 0 < x) :
    Integrable (kernel h x) := BesselJ.integrable_cosh_kernel h hh hm hx

/-- Uniform in x>0, with the exact absolute constant 2√2. -/
theorem norm_transform_le (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) {x : ℝ} (hx : 0 < x) :
    ‖transform h x‖ ≤ (2 * Real.sqrt 2) * ∫ t : ℝ, ‖h t‖ * |t| := by
  have hb := norm_integral_le_of_norm_le ((integrable_abs_test h hh hm).const_mul (Real.sqrt 2))
    (Eventually.of_forall (norm_kernel_le h hx))
  rw [integral_const_mul] at hb
  rw [transform, norm_mul]
  norm_num only [norm_mul, norm_ofNat, norm_I, mul_one]
  calc
    _ ≤ 2 * (Real.sqrt 2 * ∫ t : ℝ, ‖h t‖ * |t|) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

theorem norm_transform_le_weighted (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) {x : ℝ} (hx : 0 < x) :
    ‖transform h x‖ ≤ (2 * Real.sqrt 2) * ∫ t : ℝ, ‖h t‖ * (1 + |t|) := by
  apply (norm_transform_le h hh hm hx).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (integrable_abs_test h hh hm) hm
  intro t
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

lemma continuousAt_kernel_x (h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ContinuousAt (fun y => kernel h y t) x := by
  exact (((BesselJ.hasDerivAt_J (ν := I * (2 * t : ℝ)) (by norm_num) hx).continuousAt.div_const
    (Real.cosh (Real.pi * t) : ℂ)).mul continuousAt_const).mul continuousAt_const

theorem continuousOn_transform (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|))) :
    ContinuousOn (transform h) (Ioi 0) := by
  apply ContinuousOn.const_mul
  apply continuousOn_of_dominated (bound := fun t => Real.sqrt 2 * (‖h t‖ * |t|))
  · intro x hx
    exact (integrable_kernel h hh hm hx).aestronglyMeasurable
  · intro x hx
    exact Eventually.of_forall (norm_kernel_le h hx)
  · exact (integrable_abs_test h hh hm).const_mul _
  · exact Eventually.of_forall fun t x hx => (continuousAt_kernel_x h hx t).continuousWithinAt

lemma kernel_neg (h : ℝ → ℂ) (hr : ∀ t, (h t).im = 0) (he : ∀ t, h (-t) = h t)
    {x : ℝ} (hx : 0 < x) (t : ℝ) : kernel h x (-t) = -conj (kernel h x t) := by
  have hk : BesselJ.J (I * (2 * -t : ℝ)) x = conj (BesselJ.J (I * (2 * t : ℝ)) x) := by
    convert BesselJ.J_imaginary_conj (2 * t) hx using 1
    congr 1
    push_cast
    ring
  have hc : conj (h t) = h t := Complex.conj_eq_iff_im.mpr (hr t)
  rw [kernel, kernel, hk]
  simp only [mul_neg, Real.cosh_neg, Complex.ofReal_neg, he,
    map_mul, map_div₀, Complex.conj_ofReal, hc]
  ring

/-- Real even tests produce real transforms despite the explicit factor i. -/
theorem transform_im (h : ℝ → ℂ) (hr : ∀ t, (h t).im = 0) (he : ∀ t, h (-t) = h t)
    {x : ℝ} (hx : 0 < x) : (transform h x).im = 0 := by
  have hi : (∫ t : ℝ, kernel h x t) = -conj (∫ t : ℝ, kernel h x t) := by
    calc
      _ = ∫ t : ℝ, kernel h x (-t) := (integral_neg_eq_self (kernel h x) volume).symm
      _ = _ := by simp_rw [kernel_neg h hr he hx, integral_neg, integral_conj]
  apply Complex.conj_eq_iff_im.mp
  rw [transform, map_mul, map_mul, Complex.conj_I]
  have hc : conj (∫ t : ℝ, kernel h x t) = -(∫ t : ℝ, kernel h x t) := by
    linear_combination hi
  rw [hc, show conj (2 : ℂ) = 2 from Complex.conj_ofReal 2]
  ring

/-- Actual low Gaussian tests give a uniform O(T²) transform. -/
theorem exists_low_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    (∀ x : ℝ, 0 < x → Integrable (kernel (fun t => SpectralTest.lowTest T (t : ℂ)) x)) ∧
    ContinuousOn (transform (fun t => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) ∧
    (∀ x : ℝ, 0 < x → (transform (fun t => SpectralTest.lowTest T (t : ℂ)) x).im = 0) ∧
    ∀ x : ℝ, 0 < x → ‖transform (fun t => SpectralTest.lowTest T (t : ℂ)) x‖ ≤ C * T ^ (2 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_low_moment_bound
  refine ⟨(2 * Real.sqrt 2) * C, by positivity, ?_⟩
  intro T hT
  obtain ⟨hm, hb⟩ := hM T 1 hT (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hm hb
  have hh : Continuous (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) :=
    (SpectralTest.differentiable_lowTest T).continuous.comp Complex.continuous_ofReal
  refine ⟨fun x hx => integrable_kernel _ hh hm hx, continuousOn_transform _ hh hm, ?_, ?_⟩
  · intro x hx
    apply transform_im _ _ _ hx
    · intro t
      simp only [SpectralTest.lowTest_real, Complex.ofReal_im]
    · intro t
      simpa only [Complex.ofReal_neg] using SpectralTest.lowTest_even T (t : ℂ)
  · intro x hx
    calc
      _ ≤ (2 * Real.sqrt 2) * (C * T ^ (1 + 1 : ℝ)) :=
        (norm_transform_le_weighted _ hh hm hx).trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by norm_num; ring

/-- Actual paired-sech tests give the uniform short-interval size. -/
theorem exists_short_bound : ∃ C : ℝ, 0 < C ∧ ∀ T Δ : ℝ, 0 < Δ →
    (∀ x : ℝ, 0 < x → Integrable (kernel (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x)) ∧
    ContinuousOn (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) ∧
    (∀ x : ℝ, 0 < x → (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x).im = 0) ∧
    ∀ x : ℝ, 0 < x → ‖transform (fun t => SpectralTest.shortTest T Δ (t : ℂ)) x‖ ≤
      C * Δ * (1 + |T| + Δ) := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_short_moment_bound
  refine ⟨(2 * Real.sqrt 2) * C, by positivity, ?_⟩
  intro T Δ hΔ
  obtain ⟨hm, hb⟩ := hM T Δ 1 hΔ (by norm_num) (by norm_num)
  simp only [Real.rpow_one] at hm hb
  have hh := SpectralTest.continuous_shortTest_real T Δ
  refine ⟨fun x hx => integrable_kernel _ hh hm hx, continuousOn_transform _ hh hm, ?_, ?_⟩
  · intro x hx
    apply transform_im _ _ _ hx
    · intro t
      simp only [SpectralTest.shortTest_real, Complex.ofReal_im]
    · intro t
      simpa only [Complex.ofReal_neg] using SpectralTest.shortTest_even T Δ (t : ℂ)
  · intro x hx
    calc
      _ ≤ (2 * Real.sqrt 2) * (C * Δ * (1 + |T| + Δ)) :=
        (norm_transform_le_weighted _ hh hm hx).trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by ring

noncomputable def poissonDerivative (τ x : ℝ) : ℂ :=
  ∫ u in Ioo (-1 : ℝ) 1, I * (u : ℂ) * BesselJ.integrand (I * (τ : ℂ)) x u

lemma norm_poissonDerivative_le (τ x : ℝ) : ‖poissonDerivative τ x‖ ≤ Real.pi := by
  have hm : IntegrableOn (fun u : ℝ => (1 - u ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo (-1) 1) := by
    simpa only [zero_re, zero_sub] using BesselJ.integrable_weight_norm (ν := 0) (by norm_num)
  have hb := norm_integral_le_of_norm_le hm
    (show ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖I * (u : ℂ) * BesselJ.integrand (I * (τ : ℂ)) x u‖ ≤
        (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h := BesselJ.norm_integrand_deriv_le (I * (τ : ℂ)) x hu
      rw [BesselJ.norm_weight _ hu] at h
      simpa using h)
  simpa only [poissonDerivative, BesselJ.integral_weight_half] using hb

lemma norm_normalization_mul_pi (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖BesselJ.normalization (I * (τ : ℂ)) x‖ * Real.pi = Real.sqrt (Real.cosh (Real.pi * τ)) := by
  rw [BesselJ.normalization, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, mul_zero, sub_self, Real.rpow_zero]
  rw [add_comm (I * (τ : ℂ)), BesselJ.norm_Gamma_half_imaginary]
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hc := Real.sqrt_pos.mpr (Real.cosh_pos (Real.pi * τ))
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  nlinarith

lemma deriv_J_imaginary_eq (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (BesselJ.J (I * (τ : ℂ))) x =
      (I * (τ : ℂ)) / (x : ℂ) * BesselJ.J (I * (τ : ℂ)) x +
        BesselJ.normalization (I * (τ : ℂ)) x * poissonDerivative τ x := by
  have h := (BesselJ.hasDerivAt_normalization (I * (τ : ℂ)) hx).mul
    (BesselJ.hasDerivAt_poissonIntegral (ν := I * (τ : ℂ)) (by norm_num) x)
  rw [← BesselJ.J_eq_normalization] at h
  rw [h.deriv, BesselJ.J_eq_normalization]
  simp only [Pi.mul_apply, poissonDerivative]
  ring

/-- The true imaginary-order x derivative bound, from the differentiated Poisson integral. -/
theorem norm_deriv_J_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖deriv (BesselJ.J (I * (τ : ℂ))) x‖ ≤
      Real.sqrt (Real.cosh (Real.pi * τ)) * (1 + |τ| / x) := by
  rw [deriv_J_imaginary_eq τ hx]
  calc
    _ ≤ ‖(I * (τ : ℂ)) / (x : ℂ)‖ * ‖BesselJ.J (I * (τ : ℂ)) x‖ +
        ‖BesselJ.normalization (I * (τ : ℂ)) x‖ * ‖poissonDerivative τ x‖ := by
      simpa only [norm_mul] using norm_add_le
        ((I * (τ : ℂ)) / (x : ℂ) * BesselJ.J (I * (τ : ℂ)) x)
        (BesselJ.normalization (I * (τ : ℂ)) x * poissonDerivative τ x)
    _ ≤ (|τ| / x) * Real.sqrt (Real.cosh (Real.pi * τ)) +
        ‖BesselJ.normalization (I * (τ : ℂ)) x‖ * Real.pi := by
      simp only [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      gcongr
      · exact BesselJ.norm_J_imaginary_le τ hx
      · exact norm_poissonDerivative_le τ x
    _ = _ := by rw [norm_normalization_mul_pi τ hx]; ring

lemma continuous_poissonDerivative (x : ℝ) : Continuous (fun τ => poissonDerivative τ x) := by
  apply continuous_of_dominated (bound := fun u : ℝ => (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))
  · intro τ
    have hi := (BesselJ.integrable_u_integrand (ν := I * (τ : ℂ)) (by norm_num) x).const_mul I
    have hm := hi.aestronglyMeasurable
    simpa only [mul_assoc] using hm
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h := BesselJ.norm_integrand_deriv_le (I * (τ : ℂ)) x hu
    rw [BesselJ.norm_weight _ hu] at h
    simpa using h
  · simpa only [IntegrableOn, zero_re, zero_sub] using BesselJ.integrable_weight_norm (ν := 0) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply Continuous.const_mul
    apply Continuous.const_mul
    exact (by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ) - 1 / 2)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'))

lemma continuous_normalization_imaginary {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => BesselJ.normalization (I * (τ : ℂ)) x) := by
  have hc : Continuous (fun τ : ℝ => ((x / 2 : ℝ) : ℂ) ^ (I * (τ : ℂ))) :=
    (by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ))).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (show x / 2 ≠ 0 by positivity)))
  have hg : Continuous (fun τ : ℝ => (Complex.Gamma (I * (τ : ℂ) + 1 / 2))⁻¹) :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  convert (hc.mul hg).div_const (Real.sqrt Real.pi : ℂ) using 1
  funext τ
  simp only [BesselJ.normalization, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev]
  ring

lemma continuous_deriv_J_imaginary {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => deriv (BesselJ.J (I * (τ : ℂ))) x) := by
  simp_rw [deriv_J_imaginary_eq _ hx]
  exact (((by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ))).div_const (x : ℂ)).mul
    (BesselJ.continuous_J_imaginary hx)).add
    ((continuous_normalization_imaginary hx).mul (continuous_poissonDerivative x))

noncomputable def kernelDerivative (h : ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (BesselJ.J (I * (2 * t : ℝ))) x / (Real.cosh (Real.pi * t) : ℂ) * (t : ℂ) * h t

lemma hasDerivAt_kernel (h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y => kernel h y t) (kernelDerivative h x t) x := by
  exact (((BesselJ.hasDerivAt_J (ν := I * (2 * t : ℝ)) (by norm_num) hx).differentiableAt.hasDerivAt.div_const
    (Real.cosh (Real.pi * t) : ℂ)).mul_const (t : ℂ)).mul_const (h t)

lemma norm_deriv_J_div_cosh_le (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖deriv (BesselJ.J (I * (2 * t : ℝ))) x / (Real.cosh (Real.pi * t) : ℂ)‖ ≤
      Real.sqrt 2 * (1 + 2 * |t| / x) := by
  have hc := Real.cosh_pos (Real.pi * t)
  have hs : Real.sqrt (Real.cosh (Real.pi * (2 * t))) ≤ Real.sqrt 2 * Real.cosh (Real.pi * t) := by
    calc
      _ ≤ Real.sqrt (2 * Real.cosh (Real.pi * t) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring, Real.cosh_two_mul]
        linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ Real.sqrt (Real.cosh (Real.pi * (2 * t))) * (1 + |2 * t| / x) := norm_deriv_J_imaginary_le _ hx
    _ ≤ (Real.sqrt 2 * Real.cosh (Real.pi * t)) * (1 + 2 * |t| / x) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

lemma norm_kernelDerivative_le (h : ℝ → ℂ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖kernelDerivative h x t‖ ≤ Real.sqrt 2 * (1 + 2 / x) * (‖h t‖ * (1 + |t|) ^ 2) := by
  rw [kernelDerivative, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb : (1 + 2 * |t| / x) * |t| ≤ (1 + 2 / x) * (1 + |t|) ^ 2 := by
    have hx' : 0 ≤ 2 / x := by positivity
    have ht : 0 ≤ |t| := abs_nonneg t
    have he : 2 * |t| / x = (2 / x) * |t| := by ring
    rw [he]
    nlinarith [sq_nonneg |t|, mul_nonneg hx' ht, mul_nonneg hx' (sq_nonneg |t|)]
  calc
    _ ≤ (Real.sqrt 2 * (1 + 2 * |t| / x)) * |t| * ‖h t‖ := by
      gcongr
      exact norm_deriv_J_div_cosh_le t hx
    _ = Real.sqrt 2 * ((1 + 2 * |t| / x) * |t|) * ‖h t‖ := by ring
    _ ≤ Real.sqrt 2 * ((1 + 2 / x) * (1 + |t|) ^ 2) * ‖h t‖ := by gcongr
    _ = _ := by ring

lemma integrable_first_of_second (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ 2)) :
    Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|)) := by
  apply hm.mono' (hh.norm.mul (continuous_const.add continuous_abs)).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖‖h t‖ * (1 + |t|)‖ ≤ ‖h t‖ * (1 + |t|) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith [abs_nonneg t, sq_nonneg |t|]

lemma continuous_kernelDerivative (h : ℝ → ℂ) (hh : Continuous h) {x : ℝ} (hx : 0 < x) :
    Continuous (kernelDerivative h x) := by
  exact ((((continuous_deriv_J_imaginary hx).comp (by fun_prop)).div (by fun_prop)
    (fun t => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mul Complex.continuous_ofReal).mul hh

/-- Actual differentiation under the spectral integral using a local second-moment majorant. -/
theorem hasDerivAt_transform (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ 2)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (transform h) ((2 * I) * ∫ t : ℝ, kernelDerivative h x t) x := by
  have hm1 := integrable_first_of_second h hh hm
  have hn : ∀ᶠ y in 𝓝 x, x / 2 < y := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (kernel h y) volume := by
    filter_upwards [hn] with y hy
    exact (integrable_kernel h hh hm1 (by linarith)).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ y ∈ Ioi (x / 2), ‖kernelDerivative h y t‖ ≤
      Real.sqrt 2 * (1 + 2 / (x / 2)) * (‖h t‖ * (1 + |t|) ^ 2) := by
    apply Eventually.of_forall
    intro t y hy
    have hxy : x / 2 < y := hy
    apply (norm_kernelDerivative_le h (by linarith) t).trans
    gcongr
  have hd : ∀ᵐ t : ℝ, ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun y => kernel h y t) (kernelDerivative h y t) y :=
    Eventually.of_forall fun t y hy => hasDerivAt_kernel h
      (lt_trans (by positivity : 0 < x / 2) hy) t
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_kernel h hh hm1 hx) (continuous_kernelDerivative h hh hx).aestronglyMeasurable hb
    (hm.const_mul _) hd).2
  exact ht.const_mul (2 * I)

/-- A concrete normalized first-derivative bound, valid for every positive x. -/
theorem normalized_deriv_transform_le (h : ℝ → ℂ) (hh : Continuous h)
    (hm : Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ 2)) {x : ℝ} (hx : 0 < x) :
    x * ‖deriv (transform h) x‖ ≤
      (2 * Real.sqrt 2) * (x + 2) * ∫ t : ℝ, ‖h t‖ * (1 + |t|) ^ 2 := by
  have hb := norm_integral_le_of_norm_le (hm.const_mul (Real.sqrt 2 * (1 + 2 / x)))
    (Eventually.of_forall (norm_kernelDerivative_le h hx))
  rw [integral_const_mul] at hb
  rw [(hasDerivAt_transform h hh hm hx).deriv, norm_mul]
  norm_num only [norm_mul, norm_ofNat, norm_I, mul_one]
  calc
    _ ≤ x * (2 * (Real.sqrt 2 * (1 + 2 / x) * ∫ t : ℝ, ‖h t‖ * (1 + |t|) ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- Actual Gaussian tests also have the normalized derivative bound O((x+2)T³). -/
theorem exists_low_derivative_bound : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
    DifferentiableOn ℝ (transform (fun t => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) ∧
    ∀ x : ℝ, 0 < x → x * ‖deriv (transform (fun t => SpectralTest.lowTest T (t : ℂ))) x‖ ≤
      C * (x + 2) * T ^ (3 : ℝ) := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_low_moment_bound
  refine ⟨(2 * Real.sqrt 2) * C, by positivity, ?_⟩
  intro T hT
  obtain ⟨hm, hb⟩ := hM T 2 hT (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at hm hb
  have hh : Continuous (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) :=
    (SpectralTest.differentiable_lowTest T).continuous.comp Complex.continuous_ofReal
  refine ⟨fun x hx => (hasDerivAt_transform _ hh hm hx).differentiableAt.differentiableWithinAt, ?_⟩
  intro x hx
  calc
    _ ≤ (2 * Real.sqrt 2) * (x + 2) * (C * T ^ (1 + 2 : ℝ)) :=
      (normalized_deriv_transform_le _ hh hm hx).trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by norm_num; ring

/-- Actual paired-sech tests have the normalized derivative bound with their second moment. -/
theorem exists_short_derivative_bound : ∃ C : ℝ, 0 < C ∧ ∀ T Δ : ℝ, 0 < Δ →
    DifferentiableOn ℝ (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) ∧
    ∀ x : ℝ, 0 < x → x * ‖deriv (transform (fun t => SpectralTest.shortTest T Δ (t : ℂ))) x‖ ≤
      C * (x + 2) * Δ * (1 + |T| + Δ) ^ 2 := by
  obtain ⟨C, hC, hM⟩ := SpectralTestMoments.exists_short_moment_bound
  refine ⟨(2 * Real.sqrt 2) * C, by positivity, ?_⟩
  intro T Δ hΔ
  obtain ⟨hm, hb⟩ := hM T Δ 2 hΔ (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at hm hb
  have hh := SpectralTest.continuous_shortTest_real T Δ
  refine ⟨fun x hx => (hasDerivAt_transform _ hh hm hx).differentiableAt.differentiableWithinAt, ?_⟩
  intro x hx
  calc
    _ ≤ (2 * Real.sqrt 2) * (x + 2) * (C * Δ * (1 + |T| + Δ) ^ 2) :=
      (normalized_deriv_transform_le _ hh hm hx).trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

end DirichletWeylBound.PlusBesselTransform
