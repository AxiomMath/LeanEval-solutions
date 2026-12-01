module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactSecondInverse
open Set MeasureTheory CompactPositiveTest
open scoped ContDiff

/-- First moment cancellation of a derivative forces zero integral of its compact primitive. -/
theorem primitive_integral_zero {A : ℝ → ℝ} (hA : Good A)
    (hi : ∫ x, x * deriv A x = 0) : ∫ x, A x = 0 := by
  have hd : ContDiff ℝ ∞ (deriv A) := by simpa using hA.1.deriv'
  have hi1 : Integrable (fun x : ℝ => x * deriv A x) :=
    (continuous_id.mul hd.continuous).integrable_of_hasCompactSupport hA.2.1.deriv.mul_left
  have hi2 : Integrable (fun x : ℝ => (1:ℝ) * A x) := by
    simpa using hA.1.continuous.integrable_of_hasCompactSupport hA.2.1
  have hi3 : Integrable (fun x : ℝ => x * A x) :=
    (continuous_id.mul hA.1.continuous).integrable_of_hasCompactSupport hA.2.1.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (u' := fun _ => (1:ℝ)) (v := A) (v' := deriv A)
    (fun x _ => hasDerivAt_id x)
    (fun x _ => (hA.1.differentiable (by simp) x).hasDerivAt) hi1 hi2 hi3
  simpa [hi] using h.symm

/-- Exact compact inversion of the second derivative with its two genuine moment obstructions. -/
theorem exists_inverse {ζ : ℝ → ℝ} (hζ : Good ζ)
    (h0 : ∫ x, ζ x = 0) (h1 : ∫ x, x * ζ x = 0) :
    ∃ η : ℝ → ℝ, Good η ∧ ∀ x, deriv (deriv η) x = ζ x := by
  obtain ⟨A,hA,hAd⟩ := exists_primitive hζ h0
  have hiA : ∫ x, A x = 0 := primitive_integral_zero hA (by simp_rw [hAd]; exact h1)
  obtain ⟨B,hB,hBd⟩ := exists_primitive hA hiA
  refine ⟨B,hB,?_⟩
  intro x
  rw [show deriv B = A from funext hBd, hAd x]

end DirichletWeylBound.CompactSecondInverse
