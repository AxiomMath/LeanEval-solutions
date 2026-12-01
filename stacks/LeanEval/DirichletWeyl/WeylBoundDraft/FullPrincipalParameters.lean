module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FullPrincipalParameters
open Real

/-- The complement of the enlarged overlap is simultaneously conductor-separated
and separated from the true minus derivative height. -/
theorem separated_of_large {Q T P H η η₀ : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hη₀ : 0 ≤ η₀) (hη : 2*η ≤ η₀) (hH : 0 ≤ H)
    (hHup : H ≤ 6*T^3*Q^η) (hlarge : 36*T^6*Q^η₀ < P) :
    1 ≤ P ∧ Q^η₀ ≤ 2*π*P ∧ H^2 ≤ 2*π*P := by
  have hQ0 : 0 < Q := by linarith
  have hT6 : 1 ≤ T^6 := one_le_pow₀ hT
  have hpow : 1 ≤ Q^η₀ := Real.one_le_rpow hQ hη₀
  have hmult : 1 ≤ 36*T^6 := by linarith
  have hqP : Q^η₀ ≤ P :=
    (le_mul_of_one_le_left (Real.rpow_nonneg hQ0.le _) hmult).trans hlarge.le
  have hP : 1 ≤ P := hpow.trans hqP
  have hπ : 1 ≤ 2*π := by have := Real.pi_gt_three; linarith
  have hPphase : P ≤ 2*π*P := le_mul_of_one_le_left (by linarith) hπ
  refine ⟨hP,hqP.trans hPphase,?_⟩
  calc
    _ ≤ (6*T^3*Q^η)^2 := pow_le_pow_left₀ hH hHup 2
    _ = 36*T^6*Q^(2*η) := by
      rw [mul_pow,← Real.rpow_mul_natCast hQ0.le]
      rw [show η*((2:ℕ):ℝ)=2*η by push_cast; ring]
      ring
    _ ≤ 36*T^6*Q^η₀ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ hη) (by positivity)
    _ ≤ _ := hlarge.le.trans hPphase

end DirichletWeylBound.FullPrincipalParameters
