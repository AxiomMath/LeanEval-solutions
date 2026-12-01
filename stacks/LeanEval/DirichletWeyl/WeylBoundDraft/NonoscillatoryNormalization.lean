module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryLossBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.NonoscillatoryNormalization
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

/-- All epsilon powers of the physical scale product and the spectral phase
are absorbed with a parameter chosen before the conductor and height. -/
theorem exists_parameters (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η e : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧ 0 < e ∧ e ≤ 1 ∧
      ∀ Q T X P H S : ℝ, 1 ≤ Q → 1 ≤ T → T ≤ Q → 0 < X → 0 ≤ P → 0 ≤ H → 0 ≤ S →
      Q^(-K) ≤ X → X ≤ T^2*Q^η → X^2*P ≤ Q^(3*η) → H ≤ 6*T^2*Q^η →
      S*(1+P) ≤ Q^J →
      T^(1+2*δ)*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^N*S^e*(1+P)^e ≤
        2*6^N*T^(3+2*N)*Q^ε := by
  obtain ⟨δ,η,hδ,hδ1,hη,hbase⟩ := NonoscillatoryLossBudget.exists_parameters K hK N
    (show 0 < ε/2 by positivity)
  let e := ε/(2*(J+ε))
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    dsimp [e]
    apply (div_le_one (by positivity : 0 < 2*(J+ε))).mpr
    linarith
  have hbudget : J*e ≤ ε/2 := by
    dsimp [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(J+ε))).mpr
    nlinarith
  refine ⟨δ,η,e,hδ,hδ1,hη,he,he1,?_⟩
  intro Q T X P H S hQ hT hTQ hX hP hH hS hXlow hXup hprod hHup hSup
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hloss : S^e*(1+P)^e ≤ Q^(ε/2) := by
    rw [← Real.mul_rpow hS (by positivity)]
    calc
      _ ≤ (Q^J)^e := Real.rpow_le_rpow (by positivity) hSup he.le
      _ = Q^(J*e) := by rw [Real.rpow_mul hQ0.le]
      _ ≤ Q^(ε/2) := Real.rpow_le_rpow_of_exponent_le hQ hbudget
  have hb := hbase Q T X P H hQ hT hTQ hX hP hH hXlow hXup hprod hHup
  calc
    _ = (T^(1+2*δ)*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^N)*(S^e*(1+P)^e) := by ring
    _ ≤ (2*6^N*T^(3+2*N)*Q^(ε/2))*Q^(ε/2) := mul_le_mul hb hloss (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hQ0,show ε/2+ε/2=ε by ring]

end DirichletWeylBound.NonoscillatoryNormalization
