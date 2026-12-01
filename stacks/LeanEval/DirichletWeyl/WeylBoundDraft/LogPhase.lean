module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LogPhase

open Complex Set

noncomputable def phase (t x : ℝ) : ℝ := -t * Real.log x / (2 * Real.pi)
noncomputable def phaseFirst (t x : ℝ) : ℝ := -t / (2 * Real.pi * x)
noncomputable def phaseSecond (t x : ℝ) : ℝ := t / (2 * Real.pi * x ^ 2)
noncomputable def phaseThird (t x : ℝ) : ℝ := -t / (Real.pi * x ^ 3)
noncomputable def phaseDifference (t h x : ℝ) : ℝ := phase t (x + h) - phase t x
noncomputable def differenceFirst (t h x : ℝ) : ℝ := phaseFirst t (x + h) - phaseFirst t x
noncomputable def differenceSecond (t h x : ℝ) : ℝ := phaseSecond t (x + h) - phaseSecond t x

theorem hasDerivAt_phase (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phase t) (phaseFirst t x) x := by
  refine (((Real.hasDerivAt_log hx.ne').const_mul (-t)).div_const (2 * Real.pi)).congr_deriv ?_
  unfold phaseFirst
  field_simp

theorem hasDerivAt_phaseFirst (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phaseFirst t) (phaseSecond t x) x := by
  have hp : 2 * Real.pi * x ≠ 0 := by positivity
  refine ((hasDerivAt_const x (-t)).div
    ((hasDerivAt_id x).const_mul (2 * Real.pi)) hp).congr_deriv ?_
  unfold phaseSecond
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_phaseSecond (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phaseSecond t) (phaseThird t x) x := by
  have hp : 2 * Real.pi * x ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_const x t).div
    (((hasDerivAt_id x).pow 2).const_mul (2 * Real.pi)) hp).congr_deriv ?_
  unfold phaseThird
  simp only [id, Pi.pow_apply]
  field_simp
  ring

theorem hasDerivAt_phaseDifference (t : ℝ) {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) :
    HasDerivAt (phaseDifference t h) (differenceFirst t h x) x := by
  have hxh : 0 < x + h := by linarith
  refine (((hasDerivAt_phase t hxh).comp x ((hasDerivAt_id x).add_const h)).sub
    (hasDerivAt_phase t hx)).congr_deriv ?_
  simp [differenceFirst]

theorem hasDerivAt_differenceFirst (t : ℝ) {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) :
    HasDerivAt (differenceFirst t h) (differenceSecond t h x) x := by
  have hxh : 0 < x + h := by linarith
  refine (((hasDerivAt_phaseFirst t hxh).comp x ((hasDerivAt_id x).add_const h)).sub
    (hasDerivAt_phaseFirst t hx)).congr_deriv ?_
  simp [differenceSecond]

theorem phaseSecond_bounds {t M x : ℝ} (ht : 0 ≤ t) (hM : 1 ≤ M)
    (hx : x ∈ Icc M (3 * M)) :
    t / (18 * Real.pi * M ^ 2) ≤ phaseSecond t x ∧
      phaseSecond t x ≤ t / (2 * Real.pi * M ^ 2) := by
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hM0 hx.1
  have hlow : M ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hM0.le hx.1 2
  have hupp : x ^ 2 ≤ (3 * M) ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  constructor
  · unfold phaseSecond
    apply div_le_div_of_nonneg_left ht (by positivity)
    nlinarith [Real.pi_pos]
  · unfold phaseSecond
    apply div_le_div_of_nonneg_left ht (by positivity)
    exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The reciprocal-square secant is bounded by its endpoint derivative magnitudes. -/
theorem inverse_square_difference_bounds {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    2 * h / (x + h) ^ 3 ≤ 1 / x ^ 2 - 1 / (x + h) ^ 2 ∧
      1 / x ^ 2 - 1 / (x + h) ^ 2 ≤ 2 * h / x ^ 3 := by
  have hxh : 0 < x + h := by linarith
  have hid : 1 / x ^ 2 - 1 / (x + h) ^ 2 =
      h * (2 * x + h) / (x ^ 2 * (x + h) ^ 2) := by
    field_simp
    ring
  rw [hid]
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0 < (x + h) ^ 3)
      (by positivity : 0 < x ^ 2 * (x + h) ^ 2)).2
    have hb : 2 * x ^ 2 ≤ (2 * x + h) * (x + h) := by
      nlinarith [mul_nonneg hx.le hh, sq_nonneg h]
    have hm := mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ h * (x + h) ^ 2)
    convert hm using 1 <;> ring
  · apply (div_le_div_iff₀ (by positivity : 0 < x ^ 2 * (x + h) ^ 2)
      (by positivity : 0 < x ^ 3)).2
    have hb : (2 * x + h) * x ≤ 2 * (x + h) ^ 2 := by
      nlinarith [mul_nonneg hx.le hh, sq_nonneg h]
    have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h * x ^ 2)
    convert hm using 1 <;> ring

theorem neg_differenceSecond_bounds_at {t h x : ℝ} (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hx : 0 < x) :
    t * h / (Real.pi * (x + h) ^ 3) ≤ -differenceSecond t h x ∧
      -differenceSecond t h x ≤ t * h / (Real.pi * x ^ 3) := by
  have hi := inverse_square_difference_bounds hx hh
  have he : -differenceSecond t h x =
      (t / (2 * Real.pi)) * (1 / x ^ 2 - 1 / (x + h) ^ 2) := by
    unfold differenceSecond phaseSecond
    field_simp
    ring
  rw [he]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hi.1
      (by positivity : 0 ≤ t / (2 * Real.pi))
    refine le_of_eq_of_le ?_ hm
    field_simp
  · have hm := mul_le_mul_of_nonneg_left hi.2
      (by positivity : 0 ≤ t / (2 * Real.pi))
    refine le_of_le_of_eq hm ?_
    field_simp

theorem neg_differenceSecond_bounds {t M h x : ℝ} (ht : 0 ≤ t)
    (hM : 1 ≤ M) (hh : 0 ≤ h) (hhM : h ≤ M) (hx : x ∈ Icc M (3 * M)) :
    t * h / (64 * Real.pi * M ^ 3) ≤ -differenceSecond t h x ∧
      -differenceSecond t h x ≤ t * h / (Real.pi * M ^ 3) := by
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hM0 hx.1
  have hxh : 0 < x + h := by linarith
  have hi := neg_differenceSecond_bounds_at ht hh hx0
  constructor
  · refine le_trans ?_ hi.1
    apply div_le_div_of_nonneg_left (mul_nonneg ht hh) (by positivity)
    have hp := pow_le_pow_left₀ hxh.le (by linarith [hx.2] : x + h ≤ 4 * M) 3
    nlinarith [Real.pi_pos]
  · refine le_trans hi.2 ?_
    apply div_le_div_of_nonneg_left (mul_nonneg ht hh) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hx.1 3) Real.pi_pos.le

theorem cpow_eq_weight_mul_phase (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-(1 / 2 + I * (t : ℂ))) =
      ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * I * (phase t x : ℂ)) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx.le,
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  unfold phase
  push_cast
  field_simp
  ring

end DirichletWeylBound.LogPhase
