module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset
import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryParameters

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MinusFourierNormalization
open Real

/-- Exact normalized block coefficient. The factor C*X is the square root of
physical primal volume, and C squared is the original modulus normalization. -/
theorem block_coefficient_identity {Q C X P : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hX : 0 < X) (hP : 0 < P) (δ e : ℝ) :
    (C*X)*X^(1-2*δ)*(C^2*P/Q)^(1/2+e)*Q^(3/2+e)/(Q*C^2) =
      X^(2-2*δ)*Real.sqrt P*(C^2*P)^e := by
  have hS : 0 < C^2*P := by positivity
  have hc := NonoscillatoryParameters.conductor_cancellation hQ hS.le e
  have hsqrt : Real.sqrt (C^2*P) = C*Real.sqrt P := by
    rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq_eq_abs,abs_of_pos hC]
  have hsplit : (C^2*P)^(1/2+e) = C*Real.sqrt P*(C^2*P)^e := by
    rw [Real.rpow_add hS,← Real.sqrt_eq_rpow,hsqrt]
  have hXsplit : X^(2-2*δ) = X*X^(1-2*δ) := by
    rw [show (2:ℝ)-2*δ=1+(1-2*δ) by ring,Real.rpow_add hX,Real.rpow_one]
  calc
    _ = (C*X)*X^(1-2*δ)/C^2*((C^2*P/Q)^(1/2+e)*Q^(3/2+e)/Q) := by ring
    _ = (C*X)*X^(1-2*δ)/C^2*(C^2*P)^(1/2+e) := by rw [hc]
    _ = _ := by rw [hsplit,hXsplit]; field_simp

end DirichletWeylBound.MinusFourierNormalization
