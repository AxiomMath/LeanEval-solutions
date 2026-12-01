module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaStripKernel
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScatteringHorizontalReciprocal
open Complex Real

lemma norm_zeta_real {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 45 / x := by
  have hs : (1 : ℂ) + x ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, one_re, ofReal_re] at this
    linarith
  have hb := ZetaStripKernel.norm_regularized_le (s := 1 + (x : ℂ)) (by simp; linarith)
  have hn : ‖(1 : ℂ) + x‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by simp [abs_of_pos hx]; linarith
  rw [riemannZeta_eq_inv_sub_mul hs, norm_mul]
  simp only [add_sub_cancel_left, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ x⁻¹ * (5 * (1 + ‖(1 : ℂ) + x‖) ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ x⁻¹ * 45 := by gcongr; nlinarith [norm_nonneg ((1 : ℂ) + x)]
    _ = _ := by ring

lemma norm_zeta_double {x t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : 1 ≤ |t|) :
    ‖riemannZeta (1 + (x : ℂ) + 2 * I * t)‖ ≤ 45 * (1 + |t|) ^ 2 := by
  let s : ℂ := 1 + (x : ℂ) + 2 * I * t
  have hd : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp [s, abs_mul] at h
    linarith
  have hs : s ≠ 1 := by
    intro h
    simp [h] at hd
    norm_num at hd
  have hn : ‖s‖ ≤ 2 + 2 * |t| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    simp [s, abs_of_pos (by linarith : 0 < 1 + x), abs_mul] at h
    linarith
  have hb := ZetaStripKernel.norm_regularized_le (s := s) (by simp [s]; linarith)
  change ‖riemannZeta s‖ ≤ _
  rw [riemannZeta_eq_inv_sub_mul hs, norm_mul, norm_inv]
  calc
    _ ≤ ‖riemannZeta₁ s‖ := by
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd) (norm_nonneg (riemannZeta₁ s))
    _ ≤ 5 * (1 + ‖s‖) ^ 2 := hb
    _ ≤ 5 * (3 * (1 + |t|)) ^ 2 := by gcongr; linarith [abs_nonneg t]
    _ = _ := by ring

lemma product_lower {x : ℝ} (hx : 0 < x) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
      ‖riemannZeta (1 + (x : ℂ) + I * t)‖ ^ 4 *
      ‖riemannZeta (1 + (x : ℂ) + 2 * I * t)‖ := by
  simpa only [DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq, norm_mul, norm_pow] using
    (1 : DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hx t

/-- An integrable singularity in the distance from the line Re(s)=1 suffices for
horizontal contour edges; no uniform boundary reciprocal bound is assumed. -/
lemma norm_inverse {x t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ht : 1 ≤ |t|) :
    ‖(riemannZeta (1 + (x : ℂ) + I * t))⁻¹‖ ≤
      45 * x ^ (-(3 / 4 : ℝ)) * (1 + |t|) := by
  let A := ‖riemannZeta (1 + (x : ℂ))‖
  let B := ‖riemannZeta (1 + (x : ℂ) + I * t)‖
  let D := ‖riemannZeta (1 + (x : ℂ) + 2 * I * t)‖
  have hp : 1 ≤ A ^ 3 * B ^ 4 * D := product_lower hx t
  have hB : 0 < B := by
    have : 0 ≤ B := norm_nonneg _
    by_contra h
    have hzero : B = 0 := by linarith
    simp [hzero] at hp
    norm_num at hp
  have hr : (B⁻¹) ^ 4 ≤ A ^ 3 * D := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hB 4)]
    nlinarith [hp]
  have hA : A ≤ 45 / x := norm_zeta_real hx hx1
  have hD : D ≤ 45 * (1 + |t|) ^ 2 := norm_zeta_double hx hx1 ht
  have hpow : (x ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) = x⁻¹ ^ 3 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [norm_inv]
  change B⁻¹ ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ A ^ 3 * D := hr
    _ ≤ (45 / x) ^ 3 * (45 * (1 + |t|) ^ 2) := by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 3) hD (norm_nonneg _) (by positivity)
    _ ≤ (45 / x) ^ 3 * (45 * (1 + |t|) ^ 4) := by
      gcongr
      · linarith [abs_nonneg t]
      · norm_num
    _ = (45 * x ^ (-(3 / 4 : ℝ)) * (1 + |t|)) ^ 4 := by
      rw [mul_pow, mul_pow, hpow]
      ring

lemma integrable_majorant (t : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ =>
      45 * x ^ (-(3 / 4 : ℝ)) * (1 + |t|)) (Set.Ioo 0 1) := by
  exact (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
    (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).const_mul 45).mul_const (1 + |t|)

end DirichletWeylBound.ScatteringHorizontalReciprocal
