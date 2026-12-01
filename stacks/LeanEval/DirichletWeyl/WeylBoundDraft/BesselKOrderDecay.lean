module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalContour
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKOrderDecay

open Complex MeasureTheory Filter Set VerticalContour
open scoped Topology

/-- The Bessel kernel in the rotated coordinate w=i*u. -/
noncomputable def rotatedKernel (τ x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * Complex.cos w + (τ : ℂ) * w)

/-- The real nonnegative value of K at order zero. -/
noncomputable def zeroOrder (y : ℝ) : ℝ :=
  1 / 2 * ∫ u : ℝ, Real.exp (-y * Real.cosh u)

noncomputable def stripGaussian (a u : ℝ) : ℝ :=
  Real.exp (-a) * Real.exp (-(a / 2) * u ^ 2)

lemma K_zero_eq (y : ℝ) : BesselK.K 0 y = (zeroOrder y : ℂ) := by
  unfold BesselK.K zeroOrder
  have hi (u : ℝ) : BesselK.integrand 0 y u = (Real.exp (-y * Real.cosh u) : ℂ) := by
    simp [BesselK.integrand, ← Complex.ofReal_cosh, Complex.ofReal_exp]
  simp_rw [hi]
  rw [integral_complex_ofReal]
  push_cast
  rfl

lemma zeroOrder_nonneg (y : ℝ) : 0 ≤ zeroOrder y := by
  apply mul_nonneg (by norm_num)
  exact integral_nonneg fun _ => (Real.exp_pos _).le

lemma integrable_zero_kernel {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ => Real.exp (-y * Real.cosh u)) := by
  have h := (BesselK.integrable_integrand (0 : ℂ) hy).norm
  simpa only [BesselK.norm_integrand, zero_re, zero_mul, add_zero] using h

lemma gaussian_bound {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    Real.exp (-a * Real.cosh u) ≤ stripGaussian a u := by
  rw [stripGaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (BesselK.cosh_quadratic_lower u) ha]

lemma integrable_stripGaussian {a : ℝ} (ha : 0 < a) : Integrable (stripGaussian a) :=
  (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _

lemma stripGaussian_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (stripGaussian a) (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < a / 2) 0
  simp only [Real.rpow_zero, one_mul] at h
  change Tendsto (fun u => Real.exp (-a) * Real.exp (-(a / 2) * u ^ 2)) (cocompact ℝ) (𝓝 0)
  simpa only [mul_zero] using h.const_mul (Real.exp (-a))

lemma differentiable_rotatedKernel (τ x : ℝ) : Differentiable ℂ (rotatedKernel τ x) := by
  unfold rotatedKernel
  fun_prop

lemma norm_rotatedKernel (τ x c u : ℝ) :
    ‖rotatedKernel τ x ((c : ℂ) + (u : ℂ) * I)‖ =
      Real.exp (-x * Real.cos c * Real.cosh u + τ * c) := by
  rw [rotatedKernel, Complex.norm_exp, Complex.cos_add_mul_I]
  congr 1
  simp [Complex.cos_ofReal_re]
  ring

lemma rotatedKernel_zero (τ x u : ℝ) :
    rotatedKernel τ x ((0 : ℂ) + (u : ℂ) * I) = BesselK.integrand (I * τ) x u := by
  rw [rotatedKernel, BesselK.integrand, zero_add, Complex.cos_mul_I]
  congr 1
  ring

lemma cos_pos {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩

lemma cos_strip_le {θ c : ℝ} (_hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2)
    (hc : c ∈ Icc (-θ) 0) : Real.cos θ ≤ Real.cos c := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ -c by linarith [hc.2])
    (show θ ≤ Real.pi by linarith [Real.pi_pos]) (show -c ≤ θ by linarith [hc.1])
  simpa only [Real.cos_neg] using h

/-- Uniform decay on the complete strip supplies integrability and both edge limits. -/
theorem rotated_strip_bound {τ x θ : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) {c : ℝ} (hc : c ∈ Icc (-θ) 0) (u : ℝ) :
    ‖rotatedKernel τ x ((c : ℂ) + (u : ℂ) * I)‖ ≤ stripGaussian (x * Real.cos θ) u := by
  have hp := cos_pos hθ hθ'
  have hcos := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cos_strip_le hθ hθ' hc) hx.le) (Real.cosh_pos u).le
  have htc : τ * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ hc.2
  rw [norm_rotatedKernel]
  calc
    _ ≤ Real.exp (-(x * Real.cos θ) * Real.cosh u) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := gaussian_bound (by positivity) u

/-- Genuine contour shift from u to u+iθ, expressed in the rotated coordinate. -/
theorem K_eq_shifted_line {τ x θ : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    BesselK.K (I * τ) x = (1 / 2 : ℂ) * verticalIntegral (rotatedKernel τ x) (-θ) := by
  have ha : 0 < x * Real.cos θ := mul_pos hx (cos_pos hθ hθ')
  have ht := stripGaussian_tendsto ha
  have hc := vertical_integral_eq_of_majorant (rotatedKernel τ x) (-θ) 0
    (differentiable_rotatedKernel τ x).differentiableOn (stripGaussian (x * Real.cos θ))
    (integrable_stripGaussian ha)
    (fun c hc u => rotated_strip_bound hτ hx hθ hθ'
      (by simpa only [uIcc_of_le (show -θ ≤ 0 by linarith)] using hc) u)
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  rw [hc]
  unfold BesselK.K verticalIntegral
  simp only [ofReal_zero, rotatedKernel_zero]

lemma shifted_kernel_eq (τ x θ u : ℝ) :
    rotatedKernel τ x (((-θ : ℝ) : ℂ) + (u : ℂ) * I) =
      Complex.exp (-(x : ℂ) * Complex.cosh ((u : ℂ) + I * (θ : ℂ)) +
        (I * (τ : ℂ)) * ((u : ℂ) + I * (θ : ℂ))) := by
  rw [rotatedKernel, Complex.cos_add_mul_I]
  rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.cosh_add,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp only [ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

/-- The original real-axis integral shifted to u+iθ, with every contour condition verified. -/
theorem K_eq_shifted_integral {τ x θ : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    BesselK.K (I * τ) x = (1 / 2 : ℂ) * ∫ u : ℝ,
      Complex.exp (-(x : ℂ) * Complex.cosh ((u : ℂ) + I * (θ : ℂ)) +
        (I * (τ : ℂ)) * ((u : ℂ) + I * (θ : ℂ))) := by
  rw [K_eq_shifted_line hτ hx hθ hθ', verticalIntegral]
  simp only [shifted_kernel_eq]

/-- The shift bound retains exactly the exponential gain in imaginary order. -/
theorem norm_K_le_shift_of_nonneg {τ x θ : ℝ} (hτ : 0 ≤ τ) (hx : 0 < x)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    ‖BesselK.K (I * τ) x‖ ≤ Real.exp (-θ * τ) * zeroOrder (x * Real.cos θ) := by
  have ha : 0 < x * Real.cos θ := mul_pos hx (cos_pos hθ hθ')
  rw [K_eq_shifted_line hτ hx hθ hθ', norm_mul]
  norm_num only [norm_div, norm_one, norm_ofNat]
  have hn (u : ℝ) : ‖rotatedKernel τ x (((-θ : ℝ) : ℂ) + (u : ℂ) * I)‖ =
      Real.exp (-θ * τ) * Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
    rw [norm_rotatedKernel, Real.cos_neg, ← Real.exp_add]
    congr 1
    ring
  have hi : ‖verticalIntegral (rotatedKernel τ x) (-θ)‖ ≤
      Real.exp (-θ * τ) * ∫ u : ℝ, Real.exp (-(x * Real.cos θ) * Real.cosh u) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_zero_kernel ha).const_mul _)
      (Eventually.of_forall fun u => (hn u).le)
  calc
    _ ≤ 1 / 2 * (Real.exp (-θ * τ) * ∫ u : ℝ, Real.exp (-(x * Real.cos θ) * Real.cosh u)) :=
      mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = _ := by unfold zeroOrder; ring

theorem norm_K_le_shift (τ : ℝ) {x θ : ℝ} (hx : 0 < x)
    (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    ‖BesselK.K (I * τ) x‖ ≤ Real.exp (-θ * |τ|) * zeroOrder (x * Real.cos θ) := by
  rcases le_total 0 τ with hτ | hτ
  · simpa only [abs_of_nonneg hτ] using norm_K_le_shift_of_nonneg hτ hx hθ hθ'
  · have h := norm_K_le_shift_of_nonneg (neg_nonneg.mpr hτ) hx hθ hθ'
    have he : I * ((-τ : ℝ) : ℂ) = -(I * (τ : ℂ)) := by push_cast; ring
    simpa only [he, BesselK.K_neg_order, abs_of_nonpos hτ] using h

/-- The elementary sharp Gaussian majorant for the order-zero Bessel integral. -/
theorem zeroOrder_le {y : ℝ} (hy : 0 < y) :
    zeroOrder y ≤ Real.exp (-y) * Real.sqrt (Real.pi / (2 * y)) := by
  have hi := integral_mono (integrable_zero_kernel hy) (integrable_stripGaussian hy)
    (gaussian_bound hy.le)
  unfold zeroOrder
  calc
    _ ≤ 1 / 2 * ∫ u : ℝ, stripGaussian y u := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = 1 / 2 * (Real.exp (-y) * Real.sqrt (Real.pi / (y / 2))) := by
      simp only [stripGaussian, integral_const_mul, integral_gaussian]
    _ = _ := by
      have he : Real.pi / (y / 2) = 4 * (Real.pi / (2 * y)) := by ring
      rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hsqrt : Real.sqrt (4 : ℝ) = 2 :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [hsqrt]
      ring

lemma zeroOrder_le_sqrt {y : ℝ} (hy : 0 < y) : zeroOrder y ≤ Real.sqrt (Real.pi / (2 * y)) := by
  have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (zeroOrder_le hy).trans (by nlinarith [Real.sqrt_nonneg (Real.pi / (2 * y))])

noncomputable def shiftAngle (τ : ℝ) : ℝ := Real.pi / 2 - 1 / (1 + |τ|)

lemma shiftAngle_bounds (τ : ℝ) : 0 ≤ shiftAngle τ ∧ shiftAngle τ < Real.pi / 2 := by
  have hH : 0 < 1 + |τ| := by positivity
  have hi : 1 / (1 + |τ|) ≤ 1 := (div_le_one hH).mpr (by linarith [abs_nonneg τ])
  have hp : 0 < 1 / (1 + |τ|) := by positivity
  dsimp [shiftAngle]
  constructor <;> linarith [Real.pi_gt_three]

lemma cos_shiftAngle_lower (τ : ℝ) : 1 / (2 * (1 + |τ|)) ≤ Real.cos (shiftAngle τ) := by
  have hH : 0 < 1 + |τ| := by positivity
  have hi : 1 / (1 + |τ|) ≤ 1 := (div_le_one hH).mpr (by linarith [abs_nonneg τ])
  have hs := Real.mul_le_sin (show 0 ≤ 1 / (1 + |τ|) by positivity)
    (show 1 / (1 + |τ|) ≤ Real.pi / 2 by linarith [Real.pi_gt_three])
  have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  rw [shiftAngle, Real.cos_pi_div_two_sub]
  calc
    _ = (1 / 2 : ℝ) * (1 / (1 + |τ|)) := by field_simp
    _ ≤ (2 / Real.pi) * (1 / (1 + |τ|)) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := hs

lemma exp_shiftAngle_le (τ : ℝ) :
    Real.exp (-shiftAngle τ * |τ|) ≤ Real.exp 1 * Real.exp (-Real.pi * |τ| / 2) := by
  have hH : 0 < 1 + |τ| := by positivity
  have hi : |τ| / (1 + |τ|) ≤ 1 := (div_le_one hH).mpr (by linarith)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [shiftAngle]
  have he : -(Real.pi / 2 - 1 / (1 + |τ|)) * |τ| =
      -Real.pi * |τ| / 2 + |τ| / (1 + |τ|) := by ring
  rw [he]
  linarith

lemma sqrt_scale_bound (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.pi / (2 * (x * Real.cos (shiftAngle τ)))) ≤
      Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (1 / 2 : ℝ) := by
  have hH : 0 < 1 + |τ| := by positivity
  have hc := cos_shiftAngle_lower τ
  have hcos := cos_pos (shiftAngle_bounds τ).1 (shiftAngle_bounds τ).2
  have hden : x / (1 + |τ|) ≤ 2 * (x * Real.cos (shiftAngle τ)) := by
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * x by positivity)
    calc x / (1 + |τ|) = 2 * x * (1 / (2 * (1 + |τ|))) := by field_simp [hH.ne']
      _ ≤ 2 * x * Real.cos (shiftAngle τ) := hm
      _ = 2 * (x * Real.cos (shiftAngle τ)) := by ring
  have hd := div_le_div_of_nonneg_left Real.pi_pos.le (div_pos hx hH) hden
  calc
    _ ≤ Real.sqrt (Real.pi / (x / (1 + |τ|))) := Real.sqrt_le_sqrt hd
    _ = Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (1 / 2 : ℝ) := by
      rw [show Real.pi / (x / (1 + |τ|)) = Real.pi * (1 + |τ|) / x by field_simp [hx.ne', hH.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_neg hx.le]
      ring

/-- Imaginary-order exponential decay obtained by a genuine contour shift. -/
theorem norm_K_imaginary_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖BesselK.K (I * τ) x‖ ≤
      (Real.exp 1 * Real.sqrt Real.pi) * x ^ (-(1 / 2 : ℝ)) *
        (1 + |τ|) ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * |τ| / 2) := by
  have hθ := shiftAngle_bounds τ
  have hc := cos_pos hθ.1 hθ.2
  calc
    _ ≤ Real.exp (-shiftAngle τ * |τ|) * zeroOrder (x * Real.cos (shiftAngle τ)) :=
      norm_K_le_shift τ hx hθ.1 hθ.2
    _ ≤ (Real.exp 1 * Real.exp (-Real.pi * |τ| / 2)) *
        Real.sqrt (Real.pi / (2 * (x * Real.cos (shiftAngle τ)))) :=
      mul_le_mul (exp_shiftAngle_le τ) (zeroOrder_le_sqrt (mul_pos hx hc))
        (zeroOrder_nonneg _) (by positivity)
    _ ≤ (Real.exp 1 * Real.exp (-Real.pi * |τ| / 2)) *
        (Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) * (1 + |τ|) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sqrt_scale_bound τ hx) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.BesselKOrderDecay
