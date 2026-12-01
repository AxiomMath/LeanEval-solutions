module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshCancellationBound

lemma cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

lemma polynomial_exp_bound (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (1+L)^N * Real.exp (-L/2) ≤ 2^N * (N.factorial : ℝ) * Real.exp 1 := by
  have hp := Real.pow_div_factorial_le_exp (1+L/2) (by positivity) N
  have hf : 0 < (N.factorial : ℝ) := by positivity
  have hp' : (1+L/2)^N ≤ (N.factorial : ℝ)*Real.exp (1+L/2) := by
    simpa only [mul_comm] using (div_le_iff₀ hf).mp hp
  calc
    _ ≤ (2*(1+L/2))^N * Real.exp (-L/2) := by
      gcongr
      linarith
    _ ≤ (2^N*((N.factorial : ℝ)*Real.exp (1+L/2))) * Real.exp (-L/2) := by
      rw [mul_pow]
      gcongr
    _ = (2^N*(N.factorial : ℝ))*(Real.exp (1+L/2)*Real.exp (-L/2)) := by ring
    _ = _ := by rw [← Real.exp_add, show 1+L/2+ -L/2 = (1:ℝ) by ring]

@[expose] def constant (N : ℕ) (c : ℝ) : ℝ :=
  (1+2*c)^N + 2^N*(N.factorial : ℝ)*Real.exp 1

lemma constant_pos (N : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 < constant N c := by
  unfold constant
  positivity

/-- Cancellation of the constant term converts the hyperbolic Laplace cutoff into arbitrarily
strong inverse-logarithmic decay, with an explicit polynomial moment majorant. -/
theorem weighted_bound (N : ℕ) {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (u : ℝ) :
    (1+L)^N * |Real.exp (-Real.exp (-L) * Real.cosh (c*u))-1| ≤
      constant N c * (1+|u|)^N := by
  let z := Real.exp (-L)*Real.cosh (c*u)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hneg : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have habs : |Real.exp (-z)-1| = 1-Real.exp (-z) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have h1 : |Real.exp (-z)-1| ≤ 1 := by rw [habs]; linarith [Real.exp_pos (-z)]
  have hz' : |Real.exp (-z)-1| ≤ z := by
    rw [habs]
    linarith [Real.add_one_le_exp (-z)]
  have he : z ≤ Real.exp (-L+c*|u|) := by
    dsimp [z]
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa only [abs_mul, abs_of_nonneg hc] using cosh_le_exp_abs (c*u)
  rw [show -Real.exp (-L)*Real.cosh (c*u) = -z by dsimp [z]; ring]
  by_cases h : L ≤ 2*c*|u|
  · have hp : (1+L)^N ≤ (1+2*c)^N*(1+|u|)^N := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [abs_nonneg u]
    calc
      _ ≤ (1+L)^N*1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1+2*c)^N*(1+|u|)^N := by simpa using hp
      _ ≤ _ := by
        unfold constant
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hm : -L+c*|u| ≤ -L/2 := by linarith
    have hd : |Real.exp (-z)-1| ≤ Real.exp (-L/2) :=
      hz'.trans (he.trans (Real.exp_le_exp.mpr hm))
    calc
      _ ≤ (1+L)^N*Real.exp (-L/2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ 2^N*(N.factorial : ℝ)*Real.exp 1 := polynomial_exp_bound N hL
      _ ≤ constant N c := by
        unfold constant
        exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (constant_pos N hc).le
        (one_le_pow₀ (by linarith [abs_nonneg u]))

/-- Version for the physical variable `0<x≤1`. -/
theorem small_x (N : ℕ) {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hx1 : x ≤ 1) (u : ℝ) :
    |Real.exp (-x * Real.cosh (c*u))-1| ≤
      constant N c * (1+|u|)^N / (1+|Real.log x|)^N := by
  have hl : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  have h := weighted_bound N hc (neg_nonneg.mpr hl) u
  rw [neg_neg, Real.exp_log hx] at h
  rw [le_div_iff₀ (by positivity : 0 < (1+|Real.log x|)^N)]
  simpa only [abs_of_nonpos hl, mul_comm] using h

end DirichletWeylBound.CoshCancellationBound
