module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshCancellationBound
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogCoshKernelBounds

@[expose] def amplitude (j : ℕ) (z : ℝ) : ℝ := z^j*Real.exp (-z)
@[expose] def coefficient (j : ℕ) : ℝ := 2^j*(j.factorial:ℝ)
lemma coefficient_nonneg (j : ℕ) : 0≤coefficient j := by unfold coefficient; positivity
lemma amplitude_nonneg (j : ℕ) {z : ℝ} (hz : 0≤z) : 0≤amplitude j z := by
  unfold amplitude; positivity

lemma amplitude_exp_bound (j : ℕ) {z : ℝ} (hz : 0≤z) :
    amplitude j z ≤ coefficient j*Real.exp (-z/2) := by
  have H := Real.pow_div_factorial_le_exp (z/2) (by positivity) j
  have hf : 0<(j.factorial:ℝ) := by positivity
  have hp : (z/2)^j ≤ (j.factorial:ℝ)*Real.exp (z/2) := by
    simpa only [mul_comm] using (div_le_iff₀ hf).mp H
  calc
    amplitude j z = 2^j*(z/2)^j*Real.exp (-z) := by unfold amplitude; rw [← mul_pow]; ring
    _ ≤ (2^j*((j.factorial:ℝ)*Real.exp (z/2)))*Real.exp (-z) := by gcongr
    _ = coefficient j*(Real.exp (z/2)*Real.exp (-z)) := by unfold coefficient; ring
    _ = coefficient j*Real.exp (-z/2) := by
      rw [← Real.exp_add, show z/2 + -z = -z/2 by ring]

lemma amplitude_bound (j : ℕ) {z : ℝ} (hz : 0≤z) : amplitude j z ≤ coefficient j := by
  apply (amplitude_exp_bound j hz).trans
  exact mul_le_of_le_one_right (coefficient_nonneg j)
    (Real.exp_le_one_iff.mpr (by linarith))

lemma amplitude_succ_linear (j : ℕ) {z : ℝ} (hz : 0≤z) :
    amplitude (j+1) z ≤ coefficient j*z := by
  calc
    _ = amplitude j z*z := by unfold amplitude; rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (amplitude_bound j hz) hz

@[expose] def kernel (j : ℕ) (c r v : ℝ) : ℝ := amplitude j (Real.exp r*Real.cosh (c*v))
lemma kernel_nonneg (j : ℕ) (c r v : ℝ) : 0≤kernel j c r v :=
  amplitude_nonneg j (by positivity)
lemma kernel_bound (j : ℕ) (c r v : ℝ) : kernel j c r v ≤ coefficient j :=
  amplitude_bound j (by positivity)

lemma hasDerivAt_kernel (j : ℕ) (c r v : ℝ) :
    HasDerivAt (fun s => kernel j c s v) ((j:ℝ)*kernel j c r v-kernel (j+1) c r v) r := by
  have hz : HasDerivAt (fun s => Real.exp s*Real.cosh (c*v))
      (Real.exp r*Real.cosh (c*v)) r := (Real.hasDerivAt_exp r).mul_const _
  have H := (hz.pow j).mul hz.neg.exp
  dsimp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply] at H
  have e1 : (fun s => kernel j c s v) = (fun s => Real.exp s*Real.cosh (c*v)) ^ j *
      fun x => Real.exp (-(Real.exp x*Real.cosh (c*v))) := by
    funext s
    simp [kernel, amplitude]
  have e2 : (j:ℝ)*kernel j c r v-kernel (j+1) c r v =
      (j:ℝ)*(Real.exp r*Real.cosh (c*v))^(j-1)*(Real.exp r*Real.cosh (c*v))*
        Real.exp (-(Real.exp r*Real.cosh (c*v))) +
      (Real.exp r*Real.cosh (c*v))^j*
        (Real.exp (-(Real.exp r*Real.cosh (c*v)))*-(Real.exp r*Real.cosh (c*v))) := by
    cases j with
    | zero => simp only [kernel, amplitude, pow_zero, Nat.cast_zero]; ring
    | succ j =>
      simp only [kernel, amplitude, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      ring
  rw [e1, e2]
  exact H

/-- All positive-index Euler kernels have every inverse-logarithmic power at the small endpoint. -/
theorem negative_weighted (N j : ℕ) {c L : ℝ} (hc : 0≤c) (hL : 0≤L) (v : ℝ) :
    (1+L)^N*kernel (j+1) c (-L) v ≤
      (coefficient (j+1)*(1+2*c)^N + coefficient j*(2^N*(N.factorial:ℝ)*Real.exp 1)) *
        (1+|v|)^N := by
  let z := Real.exp (-L)*Real.cosh (c*v)
  have hz : 0≤z := by dsimp [z]; positivity
  have he : z ≤ Real.exp (-L+c*|v|) := by
    dsimp [z]
    rw [Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simpa only [abs_mul, abs_of_nonneg hc] using CoshCancellationBound.cosh_le_exp_abs (c*v)
  by_cases h : L≤2*c*|v|
  · have hp : (1+L)^N ≤ (1+2*c)^N*(1+|v|)^N := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [abs_nonneg v]
    calc
      _ ≤ (1+L)^N*coefficient (j+1) := mul_le_mul_of_nonneg_left (kernel_bound _ _ _ _) (by positivity)
      _ ≤ ((1+2*c)^N*(1+|v|)^N)*coefficient (j+1) :=
        mul_le_mul_of_nonneg_right hp (coefficient_nonneg _)
      _ ≤ _ := by
        have hp0 : 0≤coefficient j*(2^N*(N.factorial:ℝ)*Real.exp 1)*(1+|v|)^N := by
          exact mul_nonneg (mul_nonneg (coefficient_nonneg _) (by positivity)) (by positivity)
        nlinarith
  · have hz' : z ≤ Real.exp (-L/2) := he.trans (Real.exp_le_exp.mpr (by linarith))
    have hk : kernel (j+1) c (-L) v ≤ coefficient j*Real.exp (-L/2) :=
      (amplitude_succ_linear j hz).trans (mul_le_mul_of_nonneg_left hz' (coefficient_nonneg _))
    have hp := CoshCancellationBound.polynomial_exp_bound N hL
    calc
      _ ≤ (1+L)^N*(coefficient j*Real.exp (-L/2)) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ coefficient j*(2^N*(N.factorial:ℝ)*Real.exp 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hp (coefficient_nonneg j)]
      _ ≤ _ := by
        have hpow : 1≤(1+|v|)^N := one_le_pow₀ (by linarith [abs_nonneg v])
        have hA : 0≤coefficient (j+1)*(1+2*c)^N := mul_nonneg (coefficient_nonneg _) (by positivity)
        have hB : 0≤coefficient j*(2^N*(N.factorial:ℝ)*Real.exp 1) := mul_nonneg (coefficient_nonneg _) (by positivity)
        nlinarith

/-- On positive logarithmic height, exponential decay dominates every polynomial weight. -/
theorem positive_weighted (N j : ℕ) (c : ℝ) {r : ℝ} (hr : 0≤r) (v : ℝ) :
    (1+r)^N*kernel j c r v ≤ coefficient j*(2^N*(N.factorial:ℝ)*Real.exp 1) := by
  have hz : r ≤ Real.exp r*Real.cosh (c*v) := by
    have he := Real.add_one_le_exp r
    nlinarith [Real.one_le_cosh (c*v), Real.exp_pos r]
  have hk : kernel j c r v ≤ coefficient j*Real.exp (-r/2) :=
    (amplitude_exp_bound j (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (coefficient_nonneg _))
  calc
    _ ≤ (1+r)^N*(coefficient j*Real.exp (-r/2)) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = coefficient j*((1+r)^N*Real.exp (-r/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (CoshCancellationBound.polynomial_exp_bound N hr)
      (coefficient_nonneg _)

theorem global_weighted (N j : ℕ) {c : ℝ} (hc : 0≤c) :
    ∃ C : ℝ, 0≤C ∧ ∀ r v : ℝ, (1+|r|)^N*kernel (j+1) c r v ≤ C*(1+|v|)^N := by
  let P : ℝ := 2^N*(N.factorial:ℝ)*Real.exp 1
  let A : ℝ := coefficient (j+1)*(1+2*c)^N+coefficient j*P
  let B : ℝ := coefficient (j+1)*P
  have hP : 0≤P := by dsimp [P]; positivity
  have hA : 0≤A := add_nonneg (mul_nonneg (coefficient_nonneg _) (by positivity))
    (mul_nonneg (coefficient_nonneg _) hP)
  have hB : 0≤B := mul_nonneg (coefficient_nonneg _) hP
  refine ⟨A+B,add_nonneg hA hB,fun r v => ?_⟩
  have hpow : 1≤(1+|v|)^N := one_le_pow₀ (by linarith [abs_nonneg v])
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    have H := positive_weighted N (j+1) c hr v
    change (1+r)^N*kernel (j+1) c r v ≤ B at H
    nlinarith
  · have H := negative_weighted N j hc (neg_nonneg.mpr (le_of_not_ge hr)) v
    simpa only [neg_neg, abs_of_nonpos (le_of_not_ge hr)] using
      H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))

end DirichletWeylBound.LogCoshKernelBounds
