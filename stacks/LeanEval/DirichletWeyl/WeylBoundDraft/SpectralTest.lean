module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SpectralTest

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable def lowTest (T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z / (T : ℂ)) ^ 2) * (z ^ 2 + 1 / 4) / (T : ℂ) ^ 2

noncomputable def shortTest (T Δ : ℝ) (z : ℂ) : ℂ :=
  1 / Complex.cosh ((z - (T : ℂ)) / (Δ : ℂ)) +
    1 / Complex.cosh ((z + (T : ℂ)) / (Δ : ℂ))

theorem lowTest_even (T : ℝ) (z : ℂ) : lowTest T (-z) = lowTest T z := by
  simp [lowTest, neg_div]

theorem shortTest_even (T Δ : ℝ) (z : ℂ) : shortTest T Δ (-z) = shortTest T Δ z := by
  have h₁ : (-z - (T : ℂ)) / (Δ : ℂ) = -((z + (T : ℂ)) / (Δ : ℂ)) := by ring
  have h₂ : (-z + (T : ℂ)) / (Δ : ℂ) = -((z - (T : ℂ)) / (Δ : ℂ)) := by ring
  simp only [shortTest, h₁, h₂, Complex.cosh_neg]
  ring

theorem lowTest_real (T t : ℝ) : lowTest T (t : ℂ) =
    ((Real.exp (-(t / T) ^ 2) * (t ^ 2 + 1 / 4) / T ^ 2 : ℝ) : ℂ) := by
  unfold lowTest
  push_cast
  rfl

theorem shortTest_real (T Δ t : ℝ) : shortTest T Δ (t : ℂ) =
    ((1 / Real.cosh ((t - T) / Δ) + 1 / Real.cosh ((t + T) / Δ) : ℝ) : ℂ) := by
  unfold shortTest
  push_cast
  rfl

theorem lowTest_real_nonneg (T t : ℝ) : 0 ≤ (lowTest T (t : ℂ)).re := by
  rw [lowTest_real, Complex.ofReal_re]
  positivity

theorem shortTest_real_pos (T Δ t : ℝ) : 0 < (shortTest T Δ (t : ℂ)).re := by
  rw [shortTest_real, Complex.ofReal_re]
  exact add_pos (one_div_pos.mpr (Real.cosh_pos _)) (one_div_pos.mpr (Real.cosh_pos _))

/-- The low test is uniformly bounded below on the full symmetric height interval. -/
theorem lowTest_lower {T t : ℝ} (hT : 1 ≤ T) (ht : |t| ≤ T) :
    Real.exp (-1) / (4 * T ^ 2) ≤ (lowTest T (t : ℂ)).re := by
  have hT0 : 0 < T := by linarith
  have htdiv : |t / T| ≤ 1 := by
    rw [abs_div, abs_of_pos hT0]
    exact (div_le_one hT0).mpr ht
  have hsq : (t / T) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (t / T), abs_nonneg (t / T)]
  have hexp : Real.exp (-1) ≤ Real.exp (-(t / T) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [lowTest_real, Complex.ofReal_re]
  calc
    _ = (Real.exp (-1) * (1 / 4)) / T ^ 2 := by ring
    _ ≤ (Real.exp (-(t / T) ^ 2) * (t ^ 2 + 1 / 4)) / T ^ 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hexp (by nlinarith [sq_nonneg t]) (by norm_num) (Real.exp_pos _).le)
        (sq_nonneg T)

/-- The short test is bounded below on a unit interval whenever its width is at least one. -/
theorem shortTest_lower {T Δ t : ℝ} (hΔ : 1 ≤ Δ) (ht : t ∈ Icc T (T + 1)) :
    1 / Real.cosh 1 ≤ (shortTest T Δ (t : ℂ)).re := by
  have hΔ0 : 0 < Δ := by linarith
  have hu : |(t - T) / Δ| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by linarith [ht.1]), abs_of_pos hΔ0]
    apply (div_le_one hΔ0).mpr
    linarith [ht.2]
  have hcosh : Real.cosh ((t - T) / Δ) ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.mpr (by simpa using hu)
  rw [shortTest_real, Complex.ofReal_re]
  exact (one_div_le_one_div_of_le (Real.cosh_pos _) hcosh).trans
    (le_add_of_nonneg_right (one_div_nonneg.mpr (Real.cosh_pos _).le))

theorem differentiable_lowTest (T : ℝ) : Differentiable ℂ (lowTest T) := by
  unfold lowTest
  fun_prop

theorem lowTest_imaginary (T y : ℝ) : lowTest T (I * (y : ℂ)) =
    ((Real.exp ((y / T) ^ 2) * (1 / 4 - y ^ 2) / T ^ 2 : ℝ) : ℂ) := by
  have h₁ : -(I * (y : ℂ) / (T : ℂ)) ^ 2 = ((y / T : ℝ) : ℂ) ^ 2 := by
    push_cast
    rw [div_pow, mul_pow, I_sq]
    ring
  have h₂ : (I * (y : ℂ)) ^ 2 + 1 / 4 = ((1 / 4 - y ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq]
    ring
  rw [lowTest, h₁, h₂]
  push_cast
  rfl

theorem lowTest_exceptional_nonneg (T : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    0 ≤ (lowTest T (I * (y : ℂ))).re := by
  rw [lowTest_imaginary, Complex.ofReal_re]
  have hs : 0 ≤ 1 / 4 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le hs) (sq_nonneg T)

/-- The real part of cosh controls its zeros on a fixed horizontal strip. -/
theorem cosh_re_eq (z : ℂ) : (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [Complex.cosh, Real.cosh_eq]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, Real.cos_neg]
  ring

theorem cosh_re_pos {z : ℂ} (hz : |z.im| ≤ 1) : 0 < (Complex.cosh z).re := by
  rw [cosh_re_eq]
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_le_one hz)

theorem cosh_ne_zero {z : ℂ} (hz : |z.im| ≤ 1) : Complex.cosh z ≠ 0 := by
  intro he
  have h := cosh_re_pos hz
  rw [he, Complex.zero_re] at h
  exact (lt_irrefl 0) h

theorem cosh_inv_re_pos {z : ℂ} (hz : |z.im| ≤ 1) : 0 < (1 / Complex.cosh z).re := by
  rw [one_div, Complex.inv_re]
  exact div_pos (cosh_re_pos hz) (Complex.normSq_pos.mpr (cosh_ne_zero hz))

theorem shifted_im_le {Δ : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) :
    |((z - (T : ℂ)) / (Δ : ℂ)).im| ≤ 1 := by
  have hΔ0 : 0 < Δ := by linarith
  simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_div, abs_of_pos hΔ0]
  apply (div_le_one hΔ0).mpr
  exact hz.trans hΔ

theorem shortTest_re_pos {Δ : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ) {z : ℂ} (hz : |z.im| ≤ 1) :
    0 < (shortTest T Δ z).re := by
  rw [shortTest, Complex.add_re]
  apply add_pos (cosh_inv_re_pos (shifted_im_le hΔ T hz))
  apply cosh_inv_re_pos
  simpa only [Complex.ofReal_neg, sub_neg_eq_add] using shifted_im_le hΔ (-T) hz

/-- Both shifted denominators have positive real part throughout the unit strip. -/
theorem holomorphic_shortTest {Δ : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ) :
    DifferentiableOn ℂ (shortTest T Δ) {z : ℂ | |z.im| < 1} := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold shortTest
  apply DifferentiableAt.add
  · apply DifferentiableAt.div (differentiableAt_const (1 : ℂ))
      (Complex.differentiable_cosh.differentiableAt.comp z (by fun_prop))
    exact cosh_ne_zero (shifted_im_le hΔ T hz.le)
  · apply DifferentiableAt.div (differentiableAt_const (1 : ℂ))
      (Complex.differentiable_cosh.differentiableAt.comp z (by fun_prop))
    apply cosh_ne_zero
    simpa only [Complex.ofReal_neg, sub_neg_eq_add] using shifted_im_le hΔ (-T) hz.le

theorem shortTest_conj (T Δ : ℝ) (z : ℂ) :
    shortTest T Δ (starRingEnd ℂ z) = starRingEnd ℂ (shortTest T Δ z) := by
  simp only [shortTest, map_add, map_div₀, map_one, ← Complex.cosh_conj,
    map_sub, Complex.conj_ofReal]

/-- Evenness and conjugation symmetry make the exceptional test values real. -/
theorem shortTest_imaginary_real (T Δ y : ℝ) :
    (shortTest T Δ (I * (y : ℂ))).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← shortTest_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, shortTest_even]

theorem shortTest_exceptional_pos {Δ : ℝ} (hΔ : 1 ≤ Δ) (T : ℝ)
    {y : ℝ} (hy : |y| ≤ 1 / 2) : 0 < (shortTest T Δ (I * (y : ℂ))).re := by
  apply shortTest_re_pos hΔ
  simpa using hy.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)

theorem norm_lowTest_real (T t : ℝ) : ‖lowTest T (t : ℂ)‖ =
    Real.exp (-(t / T) ^ 2) * (t ^ 2 + 1 / 4) / T ^ 2 := by
  rw [lowTest_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem norm_shortTest_real (T Δ t : ℝ) : ‖shortTest T Δ (t : ℂ)‖ =
    1 / Real.cosh ((t - T) / Δ) + 1 / Real.cosh ((t + T) / Δ) := by
  rw [shortTest_real, Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_pos
  exact add_pos (one_div_pos.mpr (Real.cosh_pos _)) (one_div_pos.mpr (Real.cosh_pos _))

theorem integrable_abs_pow_gaussian {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m * Real.exp (-a * t ^ 2)) := by
  have h : Integrable (fun t : ℝ => t ^ m * Real.exp (-a * t ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq ha (s := (m : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) m; linarith))
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using h.norm

/-- Every absolute monomial times the low test is integrable. -/
theorem integrable_lowTest_weighted {T : ℝ} (hT : 1 ≤ T) (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m * ‖lowTest T (t : ℂ)‖) := by
  have ha : 0 < (T ^ 2)⁻¹ := by positivity
  have heq (t : ℝ) : |t| ^ m * ‖lowTest T (t : ℂ)‖ =
      ((|t| ^ (m + 2) * Real.exp (-(T ^ 2)⁻¹ * t ^ 2)) +
        (1 / 4) * (|t| ^ m * Real.exp (-(T ^ 2)⁻¹ * t ^ 2))) / T ^ 2 := by
    rw [norm_lowTest_real]
    have he : -(t / T) ^ 2 = -(T ^ 2)⁻¹ * t ^ 2 := by ring
    rw [he, pow_add, sq_abs]
    ring
  simp_rw [heq]
  exact ((integrable_abs_pow_gaussian ha (m + 2)).add
    ((integrable_abs_pow_gaussian ha m).const_mul (1 / 4))).div_const _

/-- The low test tends to zero faster than every real-axis monomial. -/
theorem lowTest_weighted_tendsto {T : ℝ} (hT : 1 ≤ T) (m : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ m * ‖lowTest T (t : ℂ)‖) (cocompact ℝ) (𝓝 0) := by
  have ha : 0 < (T ^ 2)⁻¹ := by positivity
  have h (k : ℕ) : Tendsto (fun t : ℝ => |t| ^ k * Real.exp (-(T ^ 2)⁻¹ * t ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (k : ℝ)
  have heq (t : ℝ) : |t| ^ m * ‖lowTest T (t : ℂ)‖ =
      ((|t| ^ (m + 2) * Real.exp (-(T ^ 2)⁻¹ * t ^ 2)) +
        (1 / 4) * (|t| ^ m * Real.exp (-(T ^ 2)⁻¹ * t ^ 2))) / T ^ 2 := by
    rw [norm_lowTest_real]
    have he : -(t / T) ^ 2 = -(T ^ 2)⁻¹ * t ^ 2 := by ring
    rw [he, pow_add, sq_abs]
    ring
  simp_rw [heq]
  simpa only [mul_zero, zero_add, zero_div] using
    ((h (m + 2)).add ((h m).const_mul (1 / 4 : ℝ))).div_const (T ^ 2)

/-- The reciprocal hyperbolic cosine has a two-sided exponential majorant. -/
theorem inv_cosh_le (x : ℝ) : 1 / Real.cosh x ≤ 2 * Real.exp (-|x|) := by
  have h : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]
  calc
    _ ≤ 1 / (Real.exp |x| / 2) := one_div_le_one_div_of_le (by positivity) h
    _ = _ := by rw [Real.exp_neg]; ring

theorem exp_shift_le {Δ : ℝ} (hΔ : 0 < Δ) (T t : ℝ) :
    Real.exp (-|(t - T) / Δ|) ≤ Real.exp (|T| / Δ) * Real.exp (-|t| / Δ) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [abs_div, abs_of_pos hΔ]
  have h : |t| ≤ |t - T| + |T| := by
    simpa only [sub_add_cancel] using abs_add_le (t - T) T
  have hd := (div_le_div_of_nonneg_right h hΔ.le)
  simp only [add_div, neg_div] at hd ⊢
  linarith

/-- An explicit exponential majorant for the short test on the real axis. -/
theorem norm_shortTest_le {Δ : ℝ} (hΔ : 0 < Δ) (T t : ℝ) :
    ‖shortTest T Δ (t : ℂ)‖ ≤ 4 * Real.exp (|T| / Δ) * Real.exp (-|t| / Δ) := by
  rw [norm_shortTest_real]
  have h₁ := (inv_cosh_le ((t - T) / Δ)).trans
    (mul_le_mul_of_nonneg_left (exp_shift_le hΔ T t) (by norm_num : (0 : ℝ) ≤ 2))
  have h₂ := (inv_cosh_le ((t + T) / Δ)).trans
    (mul_le_mul_of_nonneg_left
      (by simpa only [sub_neg_eq_add, abs_neg] using exp_shift_le hΔ (-T) t)
      (by norm_num : (0 : ℝ) ≤ 2))
  linarith

theorem continuous_shortTest_real (T Δ : ℝ) : Continuous (fun t : ℝ => shortTest T Δ (t : ℂ)) := by
  simp_rw [shortTest_real]
  apply Complex.continuous_ofReal.comp
  apply Continuous.add
  · exact continuous_const.div (Real.continuous_cosh.comp (by fun_prop))
      (fun t => (Real.cosh_pos _).ne')
  · exact continuous_const.div (Real.continuous_cosh.comp (by fun_prop))
      (fun t => (Real.cosh_pos _).ne')

theorem integrable_abs_pow_exp {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m * Real.exp (-a * |t|)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-a * t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1) (by have := Nat.cast_nonneg (α := ℝ) m; linarith) (by norm_num) ha
  have hp : IntegrableOn (fun t : ℝ => |t| ^ m * Real.exp (-a * |t|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hn : IntegrableOn (fun t : ℝ => |t| ^ m * Real.exp (-a * |t|)) (Iic 0) := by
    have h := IntegrableOn.comp_neg_Iic (μ := volume) (c := (0 : ℝ))
      (f := fun t : ℝ => |t| ^ m * Real.exp (-a * |t|))
      (by simpa only [neg_zero] using hp)
    simpa only [neg_zero, abs_neg] using h
  simpa only [Iic_union_Ici, integrableOn_univ] using hn.union hp

/-- Every absolute monomial times the short test is integrable. -/
theorem integrable_shortTest_weighted {Δ : ℝ} (hΔ : 0 < Δ) (T : ℝ) (m : ℕ) :
    Integrable (fun t : ℝ => |t| ^ m * ‖shortTest T Δ (t : ℂ)‖) := by
  have hi : Integrable (fun t : ℝ => |t| ^ m * Real.exp (-|t| / Δ)) := by
    convert integrable_abs_pow_exp (one_div_pos.mpr hΔ) m using 1
    ext t
    congr 2
    ring
  apply (hi.const_mul (4 * Real.exp (|T| / Δ))).mono'
  · exact ((continuous_abs.pow m).mul (continuous_shortTest_real T Δ).norm).aestronglyMeasurable
  · exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := mul_le_mul_of_nonneg_left (norm_shortTest_le hΔ T t) (pow_nonneg (abs_nonneg t) m)
      simpa only [mul_assoc, mul_left_comm] using h

/-- The short test tends to zero faster than every real-axis monomial. -/
theorem shortTest_weighted_tendsto {Δ : ℝ} (hΔ : 0 < Δ) (T : ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => |t| ^ m * ‖shortTest T Δ (t : ℂ)‖) (cocompact ℝ) (𝓝 0) := by
  have habs : Tendsto (abs : ℝ → ℝ) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop
  have he : Tendsto (fun t : ℝ => |t| ^ m * Real.exp (-|t| / Δ)) (cocompact ℝ) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (1 / Δ)
      (one_div_pos.mpr hΔ)).comp habs
    simp only [Real.rpow_natCast, Function.comp_def] at h
    convert h using 1
    ext t
    congr 2
    ring
  apply squeeze_zero (fun t => by positivity)
    (fun t => mul_le_mul_of_nonneg_left (norm_shortTest_le hΔ T t) (pow_nonneg (abs_nonneg t) m))
  have he' := he.const_mul (4 * Real.exp (|T| / Δ))
  rw [mul_zero] at he'
  convert he' using 1
  ext t
  ring

end DirichletWeylBound.SpectralTest
