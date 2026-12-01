module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter Real
open scoped Topology FourierTransform

namespace DirichletWeylBound.CoshStationaryPhase

def gaussian (b : ℂ) (u : ℝ) : ℂ := Complex.exp (-b * (u : ℂ) ^ 2)

def gaussianFactor (b : ℂ) : ℂ := ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)

def dualGaussian (b : ℂ) (ξ : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / b)

lemma integrable_gaussian {b : ℂ} (hb : 0 < b.re) : Integrable (gaussian b) := by
  unfold gaussian
  simpa only [neg_mul] using integrable_cexp_neg_mul_sq hb

lemma integral_fourierInv_mul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ u : ℝ, (𝓕⁻ f) u * g u) = ∫ ξ : ℝ, f ξ * (𝓕⁻ g) ξ := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := -innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner.neg hf hg
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    ext
    simp
  rw [hflip] at h
  exact h

lemma fourierInv_gaussian {b : ℂ} (hb : 0 < b.re) (ξ : ℝ) :
    (𝓕⁻ (gaussian b)) ξ = gaussianFactor b * dualGaussian b ξ := by
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
  calc
    (∫ u : ℝ, Complex.exp (↑(-2 * π * u * -ξ) * I) • gaussian b u) =
        ∫ u : ℝ, Complex.exp (I * (2 * (π : ℂ) * ξ) * u) *
          Complex.exp (-b * (u : ℂ) ^ 2) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [smul_eq_mul, gaussian]
      congr 2
      push_cast
      ring
    _ = ((π : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-(2 * (π : ℂ) * ξ) ^ 2 / (4 * b)) :=
      fourierIntegral_gaussian hb _
    _ = gaussianFactor b * dualGaussian b ξ := by
      unfold gaussianFactor dualGaussian
      congr 2
      ring

lemma gaussian_duality (H : SchwartzMap ℝ ℂ) {b : ℂ} (hb : 0 < b.re) :
    (∫ u : ℝ, H u * gaussian b u) =
      gaussianFactor b * ∫ ξ : ℝ, (𝓕 H) ξ * dualGaussian b ξ := by
  have h := integral_fourierInv_mul (𝓕 H).integrable (integrable_gaussian hb)
  have hinv : 𝓕⁻ ((𝓕 H : SchwartzMap ℝ ℂ) : ℝ → ℂ) = (H : ℝ → ℂ) := by
    change 𝓕⁻ (𝓕 (H : ℝ → ℂ)) = (H : ℝ → ℂ)
    exact H.continuous.fourierInv_fourier_eq H.integrable (𝓕 H).integrable
  rw [hinv] at h
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [fourierInv_gaussian hb]
  ring

lemma norm_gaussian_le_one {b : ℂ} (hb : 0 ≤ b.re) (u : ℝ) : ‖gaussian b u‖ ≤ 1 := by
  unfold gaussian
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, ← Complex.ofReal_pow, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact neg_nonpos.mpr (mul_nonneg hb (sq_nonneg u))

lemma norm_dualGaussian_le_one {b : ℂ} (hb : 0 ≤ b.re) (ξ : ℝ) :
    ‖dualGaussian b ξ‖ ≤ 1 := by
  unfold dualGaussian
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(π : ℂ) ^ 2 * (ξ : ℂ) ^ 2 / b).re =
      -(π ^ 2 * ξ ^ 2) * b⁻¹.re := by
    simp [← Complex.ofReal_pow, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (by rw [Complex.inv_re]; exact mul_nonneg hb (inv_nonneg.mpr (Complex.normSq_nonneg _)))

def abelParameter (η x : ℝ) : ℂ := (η : ℂ) - I * x / 2

lemma abelParameter_re (η x : ℝ) : (abelParameter η x).re = η := by
  simp [abelParameter]

lemma abelParameter_zero_ne {x : ℝ} (hx : 0 < x) : abelParameter 0 x ≠ 0 := by
  simp [abelParameter, hx.ne']

lemma tendsto_gaussian_integral (H : SchwartzMap ℝ ℂ) (x : ℝ) :
    Tendsto (fun η : ℝ => ∫ u : ℝ, H u * gaussian (abelParameter η x) u)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, H u * gaussian (abelParameter 0 x) u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖H u‖)
  · exact Eventually.of_forall (fun η =>
      (H.continuous.mul (by unfold gaussian abelParameter; fun_prop)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun u => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_gaussian_le_one
        (by rw [abelParameter_re]; exact le_of_lt hη) u) (norm_nonneg _)).trans_eq (mul_one _))
  · exact H.integrable.norm
  · exact Eventually.of_forall (fun u => by
      have hc : Continuous (fun η : ℝ => H u * gaussian (abelParameter η x) u) := by
        unfold gaussian abelParameter
        fun_prop
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)

lemma tendsto_dualGaussian_integral (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun η : ℝ => ∫ ξ : ℝ, (𝓕 H) ξ * dualGaussian (abelParameter η x) ξ)
      (𝓝[>] 0) (𝓝 (∫ ξ : ℝ, (𝓕 H) ξ * dualGaussian (abelParameter 0 x) ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 H) ξ‖)
  · exact Eventually.of_forall (fun η =>
      ((𝓕 H).continuous.mul (by unfold dualGaussian; fun_prop)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact Eventually.of_forall (fun ξ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_dualGaussian_le_one
        (by rw [abelParameter_re]; exact le_of_lt hη) ξ) (norm_nonneg _)).trans_eq (mul_one _))
  · exact (𝓕 H).integrable.norm
  · exact Eventually.of_forall (fun ξ => by
      have hc : ContinuousAt (fun η : ℝ => (𝓕 H) ξ * dualGaussian (abelParameter η x) ξ) 0 := by
        unfold dualGaussian
        apply ContinuousAt.mul continuousAt_const
        apply Complex.continuous_exp.continuousAt.comp
        exact continuousAt_const.div (by unfold abelParameter; fun_prop) (abelParameter_zero_ne hx)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds)

lemma boundary_ratio {x : ℝ} (hx : 0 < x) :
    (π : ℂ) / abelParameter 0 x = (2 * π / x : ℝ) * I := by
  apply (div_eq_iff (abelParameter_zero_ne hx)).mpr
  unfold abelParameter
  push_cast
  field_simp
  ring_nf
  simp [I_sq, hx.ne']

lemma gaussianFactor_boundary {x : ℝ} (hx : 0 < x) :
    gaussianFactor (abelParameter 0 x) =
      (Real.sqrt (2 * π / x) : ℂ) * Complex.exp (I * π / 4) := by
  have ha : 0 < 2 * π / x := by positivity
  rw [gaussianFactor, boundary_ratio hx,
    Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') I_ne_zero),
    Complex.log_ofReal_mul ha I_ne_zero, Complex.log_I]
  have he : ((Real.log (2 * π / x) : ℂ) + (π : ℂ) / 2 * I) * (1 / 2 : ℂ) =
      (Real.log (2 * π / x) : ℂ) / 2 + I * π / 4 := by ring
  rw [he, Complex.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma tendsto_gaussianFactor {x : ℝ} (hx : 0 < x) :
    Tendsto (fun η : ℝ => gaussianFactor (abelParameter η x))
      (𝓝[>] 0) (𝓝 (gaussianFactor (abelParameter 0 x))) := by
  have hc : ContinuousAt (fun η : ℝ => (π : ℂ) / abelParameter η x) 0 :=
    continuousAt_const.div (by unfold abelParameter; fun_prop) (abelParameter_zero_ne hx)
  have hs : (π : ℂ) / abelParameter 0 x ∈ Complex.slitPlane := by
    rw [boundary_ratio hx, Complex.mem_slitPlane_iff]
    right
    simpa using ne_of_gt (by positivity : 0 < 2 * π / x)
  exact (hc.tendsto.cpow tendsto_const_nhds hs).mono_left nhdsWithin_le_nhds

lemma stationary_phase_boundary (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ, H u * gaussian (abelParameter 0 x) u) =
      gaussianFactor (abelParameter 0 x) *
        ∫ ξ : ℝ, (𝓕 H) ξ * dualGaussian (abelParameter 0 x) ξ := by
  apply tendsto_nhds_unique (tendsto_gaussian_integral H x)
  apply ((tendsto_gaussianFactor hx).mul (tendsto_dualGaussian_integral H hx)).congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (gaussian_duality H (by rw [abelParameter_re]; exact hη)).symm

lemma gaussian_boundary (x u : ℝ) :
    gaussian (abelParameter 0 x) u = Complex.exp (I * x * u ^ 2 / 2) := by
  unfold gaussian abelParameter
  congr 1
  simp only [Complex.ofReal_zero]
  ring

lemma dualGaussian_boundary {x : ℝ} (_hx : 0 < x) (ξ : ℝ) :
    dualGaussian (abelParameter 0 x) ξ =
      Complex.exp (-2 * (π : ℂ) ^ 2 * I * ξ ^ 2 / x) := by
  unfold dualGaussian abelParameter
  congr 1
  simp only [Complex.ofReal_zero, zero_sub]
  field_simp
  simp [I_sq]
  ring

lemma stationary_phase (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ, H u * Complex.exp (I * x * u ^ 2 / 2)) =
      (Real.sqrt (2 * π / x) : ℂ) * Complex.exp (I * π / 4) *
        ∫ ξ : ℝ, (𝓕 H) ξ * Complex.exp (-2 * (π : ℂ) ^ 2 * I * ξ ^ 2 / x) := by
  simpa only [gaussian_boundary, gaussianFactor_boundary hx, dualGaussian_boundary hx]
    using stationary_phase_boundary H hx

def dualPhase (x ξ : ℝ) : ℂ := Complex.exp (I * ((-2 * π ^ 2 * ξ ^ 2 / x : ℝ) : ℂ))

lemma dualPhase_eq (x ξ : ℝ) : dualPhase x ξ =
    Complex.exp (-2 * (π : ℂ) ^ 2 * I * ξ ^ 2 / x) := by
  unfold dualPhase
  congr 1
  push_cast
  ring

lemma norm_dualPhase (x ξ : ℝ) : ‖dualPhase x ξ‖ = 1 := by
  exact Complex.norm_exp_I_mul_ofReal _

lemma norm_dualPhase_sub_one {x : ℝ} (hx : 0 < x) (ξ : ℝ) :
    ‖dualPhase x ξ - 1‖ ≤ (2 * π ^ 2 / x) * ξ ^ 2 := by
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos hx, abs_of_nonneg (sq_nonneg π), abs_of_nonneg (sq_nonneg ξ)]
  norm_num
  ring

lemma integrable_dualPhase (H : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun ξ : ℝ => (𝓕 H) ξ * dualPhase x ξ) := by
  have hc : Continuous (fun ξ : ℝ => (𝓕 H) ξ * dualPhase x ξ) :=
    (𝓕 H).continuous.mul (by unfold dualPhase; fun_prop)
  apply ((𝓕 H : SchwartzMap ℝ ℂ).integrable (μ := volume)).norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun ξ => by simp only [norm_mul, norm_dualPhase, mul_one]; rfl)

lemma integrable_spatialPhase (H : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (fun u : ℝ => H u * Complex.exp (I * x * u ^ 2 / 2)) := by
  apply H.integrable.norm.mono' (H.continuous.mul (by fun_prop)).aestronglyMeasurable
  exact Eventually.of_forall (fun u => by
    change ‖H u * Complex.exp (I * x * u ^ 2 / 2)‖ ≤ ‖H u‖
    rw [norm_mul]
    have he : I * (x : ℂ) * (u : ℂ) ^ 2 / 2 = I * ((x * u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_exp_I_mul_ofReal, mul_one])

lemma integral_fourier (H : SchwartzMap ℝ ℂ) : (∫ ξ : ℝ, (𝓕 H) ξ) = H 0 := by
  have h := congrArg (fun f : ℝ → ℂ => f 0)
    (H.continuous.fourierInv_fourier_eq H.integrable (𝓕 H).integrable)
  rw [fourierInv_eq_fourier_neg, neg_zero, fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
  exact h

def secondMoment (H : SchwartzMap ℝ ℂ) : ℝ := ∫ ξ : ℝ, ξ ^ 2 * ‖(𝓕 H) ξ‖

lemma integrable_secondMoment (H : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => ξ ^ 2 * ‖(𝓕 H) ξ‖) := by
  have h := (𝓕 H : SchwartzMap ℝ ℂ).integrable_pow_mul volume 2
  simpa only [Real.norm_eq_abs, sq_abs] using h

lemma dual_remainder_bound (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(∫ ξ : ℝ, (𝓕 H) ξ * dualPhase x ξ) - H 0‖ ≤
      (2 * π ^ 2 / x) * secondMoment H := by
  rw [← integral_fourier H, ← integral_sub (integrable_dualPhase H x) (𝓕 H).integrable]
  apply (norm_integral_le_integral_norm _).trans
  rw [secondMoment, ← integral_const_mul]
  apply integral_mono
  · exact ((integrable_dualPhase H x).sub (𝓕 H).integrable).norm
  · exact (integrable_secondMoment H).const_mul _
  · intro ξ
    dsimp only
    rw [← mul_sub_one, norm_mul]
    calc
      _ ≤ ‖(𝓕 H) ξ‖ * ((2 * π ^ 2 / x) * ξ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_dualPhase_sub_one hx ξ) (norm_nonneg _)
      _ = _ := by ring

lemma stationary_remainder_bound (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(∫ u : ℝ, H u * Complex.exp (I * x * u ^ 2 / 2)) -
      (Real.sqrt (2 * π / x) : ℂ) * Complex.exp (I * π / 4) * H 0‖ ≤
      Real.sqrt (2 * π / x) * (2 * π ^ 2 / x) * secondMoment H := by
  rw [stationary_phase H hx]
  simp_rw [← dualPhase_eq]
  rw [← mul_sub, norm_mul]
  have hn : ‖(Real.sqrt (2 * π / x) : ℂ) * Complex.exp (I * π / 4)‖ = Real.sqrt (2 * π / x) := by
    have he : I * (π : ℂ) / 4 = I * ((π / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, he, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dual_remainder_bound H hx) (Real.sqrt_nonneg _)

lemma remainder_coefficient {x : ℝ} (hx : 0 < x) :
    Real.sqrt (2 * π / x) * (2 * π ^ 2 / x) =
      (Real.sqrt (2 * π) * (2 * π ^ 2)) * x ^ (-3 / 2 : ℝ) := by
  rw [Real.sqrt_div (by positivity), div_mul_div_comm]
  have he : Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      x ^ (1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  rw [he, div_eq_mul_inv, ← Real.rpow_neg hx.le]
  norm_num

lemma stationary_remainder_rpow (H : SchwartzMap ℝ ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(∫ u : ℝ, H u * Complex.exp (I * x * u ^ 2 / 2)) -
      (Real.sqrt (2 * π / x) : ℂ) * Complex.exp (I * π / 4) * H 0‖ ≤
      (Real.sqrt (2 * π) * (2 * π ^ 2)) * x ^ (-3 / 2 : ℝ) * secondMoment H := by
  simpa only [remainder_coefficient hx] using stationary_remainder_bound H hx

end DirichletWeylBound.CoshStationaryPhase
