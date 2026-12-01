module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CuspFourierPhase
open Complex
open scoped ContDiff ComplexConjugate

@[expose] def frequency (n : ℤ) : ℂ := 2 * Real.pi * I * (n : ℂ)
@[expose] def phase (n : ℤ) (x : ℝ) : ℂ := exp (frequency n * (x : ℂ))

theorem phase_ne_zero (n : ℤ) (x : ℝ) : phase n x ≠ 0 := exp_ne_zero _

theorem smooth (n : ℤ) : ContDiff ℝ ∞ (phase n) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem hasDerivAt (n : ℤ) (x : ℝ) :
    HasDerivAt (phase n) (frequency n * phase n x) x := by
  change HasDerivAt (fun y : ℝ => exp (frequency n * (y : ℂ))) _ x
  simpa only [phase, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, one_mul, mul_comm] using
    (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (frequency n)).cexp)

theorem deriv_phase (n : ℤ) : deriv (phase n) = fun x => frequency n * phase n x :=
  funext (fun x => (hasDerivAt n x).deriv)

theorem second_phase (n : ℤ) : deriv (deriv (phase n)) =
    fun x => frequency n ^ 2 * phase n x := by
  rw [deriv_phase]
  funext x
  simpa only [pow_two, mul_assoc] using ((hasDerivAt n x).const_mul (frequency n)).deriv

theorem frequency_sq (n : ℤ) : frequency n ^ 2 = -(4 * (Real.pi : ℂ)^2 * (n : ℂ)^2) := by
  dsimp [frequency]
  calc
    _ = 4 * (Real.pi : ℂ)^2 * (n : ℂ)^2 * I^2 := by ring
    _ = _ := by rw [I_sq]; ring

theorem periodic (n : ℤ) : Function.Periodic (phase n) 1 := by
  intro x
  have hi : exp (frequency n) = 1 := by
    have h := (Complex.exp_periodic.int_mul n).eq
    simpa only [zero_add, exp_zero, frequency, mul_comm, mul_left_comm, mul_assoc] using h
  dsimp [phase]
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, exp_add, hi, mul_one]

theorem norm_phase (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [frequency]

theorem conj_phase (n : ℤ) (x : ℝ) : conj (phase n x) = phase (-n) x := by
  rw [phase, ← Complex.exp_conj]
  congr 1
  simp [frequency, map_mul, map_ofNat]

end DirichletWeylBound.CuspFourierPhase
