module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L6-W: branch ("Maslov wrap") lemma for principal square roots

For `z w ≠ 0`, the principal logarithm satisfies `log (z w) = log z + log w + 2π i k` with `k = 0`
iff
`arg z + arg w ∈ (-π, π]`, `k = -1` if `arg z + arg w > π`, `k = 1` if `≤ -π`.  Consequently for an
exponent `e`
with `Complex.exp (2π i e) = -1` (e.g. `e = ±1/2`) one gets `(z w)^e = ± z^e w^e`, sign `-` exactly
when the arguments wrap.
-/

@[expose] public section

namespace DirichletWeylBound.POS.Equiv.Weil
open Complex Real
local notation "cexp" => Complex.exp
local notation "clog" => Complex.log

/-- The argument of a product is the sum of the arguments up to an integer multiple of `2π`. -/
lemma exists_arg_mul_eq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ k : ℤ, arg (z * w) = arg z + arg w + 2 * π * k := by
  have h := arg_mul_coe_angle hz hw
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩

lemma arg_mul_eq_of_gt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : π < arg z + arg w) :
    arg (z * w) = arg z + arg w - 2 * π := by
  obtain ⟨k, hk⟩ := exists_arg_mul_eq hz hw
  have h1 := neg_pi_lt_arg (z * w)
  have h2 := arg_le_pi (z * w)
  have h3 := neg_pi_lt_arg z
  have h4 := arg_le_pi z
  have h5 := neg_pi_lt_arg w
  have h6 := arg_le_pi w
  have a : k ≤ -1 := by
    by_contra hc; push Not at hc
    have : (0 : ℝ) ≤ k := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
    nlinarith [pi_pos]
  have b : -1 ≤ k := by
    by_contra hc; push Not at hc
    have : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
    nlinarith [pi_pos]
  have : k = -1 := by omega
  subst this; simpa [sub_eq_add_neg, mul_comm] using hk

lemma arg_mul_eq_of_le_neg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z + arg w ≤ -π) :
    arg (z * w) = arg z + arg w + 2 * π := by
  obtain ⟨k, hk⟩ := exists_arg_mul_eq hz hw
  have h1 := neg_pi_lt_arg (z * w)
  have h2 := arg_le_pi (z * w)
  have h3 := neg_pi_lt_arg z
  have h5 := neg_pi_lt_arg w
  have : k = 1 := by
    have a : (k : ℝ) < 2 := by nlinarith [pi_pos]
    have b : (0 : ℝ) < k := by nlinarith [pi_pos]
    have a' : k < 2 := by exact_mod_cast a
    have b' : 0 < k := by exact_mod_cast b
    omega
  subst this; simpa [mul_comm] using hk

lemma log_mul_of_arg_add_gt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : π < arg z + arg w) :
    log (z * w) = log z + log w - 2 * π * I := by
  have := arg_mul_eq_of_gt hz hw h
  simp only [Complex.log, Complex.norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2
      hw), this]
  push_cast; ring

lemma log_mul_of_arg_add_le_neg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z + arg w ≤ -π) :
    log (z * w) = log z + log w + 2 * π * I := by
  have := arg_mul_eq_of_le_neg hz hw h
  simp only [Complex.log, Complex.norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2
      hw), this]
  push_cast; ring

lemma cpow_mul_of_arg_add_mem {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : arg z + arg w ∈ Set.Ioc (-π) π) (e : ℂ) : (z * w) ^ e = z ^ e * w ^ e := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hz hw), cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hw,
    (Complex.log_mul_eq_add_log_iff hz hw).2 h, add_mul, Complex.exp_add]

lemma cpow_mul_of_arg_add_gt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : π < arg z + arg w)
    {e : ℂ} (he : Complex.exp (2 * π * I * e) = -1) : (z * w) ^ e = -(z ^ e * w ^ e) := by
  have he' : Complex.exp (-(2 * π * I * e)) = -1 := by rw [Complex.exp_neg, he]; norm_num
  rw [cpow_def_of_ne_zero (mul_ne_zero hz hw), cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hw,
    log_mul_of_arg_add_gt hz hw h,
    show (log z + log w - 2 * π * I) * e = log z * e + log w * e + -(2 * π * I * e) by ring,
    Complex.exp_add, Complex.exp_add, he']
  ring

lemma cpow_mul_of_arg_add_le_neg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z + arg w ≤ -π)
    {e : ℂ} (he : Complex.exp (2 * π * I * e) = -1) : (z * w) ^ e = -(z ^ e * w ^ e) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hz hw), cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hw,
    log_mul_of_arg_add_le_neg hz hw h, add_mul, Complex.exp_add, add_mul, Complex.exp_add, he]
  ring

lemma exp_two_pi_I_mul_half : Complex.exp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
  rw [show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_pi_mul_I]

lemma exp_two_pi_I_mul_neg_half : Complex.exp (2 * π * I * (-1 / 2 : ℂ)) = -1 := by
  rw [show 2 * (π : ℂ) * I * (-1 / 2) = -(π * I) by ring, Complex.exp_neg, exp_pi_mul_I]; norm_num

/-- `(z w)^(1/2)` when the arguments do not wrap. -/
lemma cpow_half_mul_of_arg_add_mem {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : arg z + arg w ∈ Set.Ioc (-π) π) : (z * w) ^ (1 / 2 : ℂ) = z ^ (1 / 2 : ℂ) * w ^ (1 /
        2 : ℂ) :=
  cpow_mul_of_arg_add_mem hz hw h _

lemma cpow_half_mul_of_arg_add_gt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : π < arg z + arg w) :
    (z * w) ^ (1 / 2 : ℂ) = -(z ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) :=
  cpow_mul_of_arg_add_gt hz hw h exp_two_pi_I_mul_half

lemma cpow_half_mul_of_arg_add_le_neg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z + arg w ≤ -π) :
    (z * w) ^ (1 / 2 : ℂ) = -(z ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) :=
  cpow_mul_of_arg_add_le_neg hz hw h exp_two_pi_I_mul_half

/-- Exponent `-1/2` version of the wrap lemma. -/
lemma cpow_neg_half_mul_of_arg_add_gt {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : π < arg z + arg w) :
    (z * w) ^ (-1 / 2 : ℂ) = -(z ^ (-1 / 2 : ℂ) * w ^ (-1 / 2 : ℂ)) :=
  cpow_mul_of_arg_add_gt hz hw h exp_two_pi_I_mul_neg_half

lemma cpow_neg_half_mul_of_arg_add_le_neg {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : arg z + arg w ≤
    -π) :
    (z * w) ^ (-1 / 2 : ℂ) = -(z ^ (-1 / 2 : ℂ) * w ^ (-1 / 2 : ℂ)) :=
  cpow_mul_of_arg_add_le_neg hz hw h exp_two_pi_I_mul_neg_half

/-- **Upper half plane form.**  For `τ` in the upper half plane and `u` with `Im u ≠ 0`, with `e =
±1/2`,
`(τ u)^e = s τ^e u^e`, where `s = -1` iff `Im u > 0` and `arg τ + arg u > π`. -/
lemma cpow_mul_upper {τ u : ℂ} (hτ : 0 < τ.im) (hu : u.im ≠ 0) {e : ℂ}
    (he : Complex.exp (2 * π * I * e) = -1) :
    (τ * u) ^ e = (if 0 < u.im ∧ π < arg τ + arg u then -1 else 1) * (τ ^ e * u ^ e) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have h1 : 0 ≤ arg τ := arg_nonneg_iff.2 hτ.le
  have h2 : arg τ ≤ π := arg_le_pi τ
  split_ifs with hc
  · rw [neg_one_mul]; exact cpow_mul_of_arg_add_gt hτ0 hu0 hc.2 he
  · rw [one_mul]
    apply cpow_mul_of_arg_add_mem hτ0 hu0
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have := arg_neg_iff.2 hneg
      have := neg_pi_lt_arg u
      constructor <;> linarith [pi_pos]
    · have := arg_le_pi u
      have := arg_nonneg_iff.2 hpos.le
      constructor
      · linarith [pi_pos]
      · push Not at hc; exact hc hpos

/-- The form consumed by the Weil multiplier lemma: exponent `expB b ∈ {1/2, -1/2}`. -/
lemma cpow_expB_mul_upper (b : Bool) {τ u : ℂ} (hτ : 0 < τ.im) (hu : u.im ≠ 0) :
    (τ * u) ^ expB b =
      (if 0 < u.im ∧ π < arg τ + arg u then -1 else 1) * (τ ^ expB b * u ^ expB b) := by
  apply cpow_mul_upper hτ hu
  cases b
  · simpa [expB] using exp_two_pi_I_mul_half
  · simpa [expB] using exp_two_pi_I_mul_neg_half

end DirichletWeylBound.POS.Equiv.Weil
