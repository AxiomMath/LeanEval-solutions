module

import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrincipalOverlapParameters
open Real

/-- Enlarging the small-phase range by R costs at most R squared. -/
theorem phase_rescale {P R : ℝ} (hP : 0 ≤ P) (hR : 1 ≤ R) :
    P*(1+2*π*P)^(1/2:ℝ) ≤
      R^2*((P/R)*(1+2*π*(P/R))^(1/2:ℝ)) := by
  have hR0 : 0 < R := by linarith
  have hPR : 0 ≤ P/R := div_nonneg hP hR0.le
  have hbase : 1+2*π*P ≤ R^2*(1+2*π*(P/R)) := by
    have hEq : R*(1+2*π*(P/R)) = R+2*π*P := by field_simp
    calc
      _ ≤ R*(1+2*π*(P/R)) := by rw [hEq]; linarith
      _ ≤ R^2*(1+2*π*(P/R)) := by
        apply mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R^2)
        positivity
  have hsqrt : (1+2*π*P)^(1/2:ℝ) ≤ R*(1+2*π*(P/R))^(1/2:ℝ) := by
    calc
      _ ≤ (R^2*(1+2*π*(P/R)))^(1/2:ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (sq_nonneg R) (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq_eq_abs, abs_of_pos hR0]
  calc
    _ ≤ P*(R*(1+2*π*(P/R))^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hsqrt hP
    _ = _ := by field_simp

/-- Uniform small-phase numerology with an independent enlarged phase radius. -/
theorem bound (N : ℕ) {Q T X P H S W L δ η e R : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hX : 0 < X) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (hR : 1 ≤ R) (hXlow : Q^(-L) ≤ X) (hXP : X^2*P ≤ Q^(3*η))
    (hPup : P ≤ R*Q^η) (hWup : W ≤ Q^2*T^2*Q^η)
    (hHup : H ≤ 6*T^3*Q^η) (hSup : S ≤ Q^(2*L+1)) :
    W*X^(1-2*δ)*T^3*H^N*P*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 ≤
      R^2*((6:ℝ)^N*(1+2*π)*T^(5+3*N)*Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e)) := by
  have hR0 : 0 < R := by linarith
  have hPR : 0 ≤ P/R := div_nonneg hP hR0.le
  have hPRle : P/R ≤ P := div_le_self hP hR
  have hnum := PrincipalSmallPhaseParameters.bound N hQ hT hX hPR hH hS hW
    hδ hη he hXlow ((mul_le_mul_of_nonneg_left hPRle (sq_nonneg X)).trans hXP)
    ((div_le_iff₀ hR0).mpr (by simpa only [mul_comm] using hPup)) hWup hHup hSup
  have hphase := phase_rescale hP hR
  have hfactor : 0 ≤ W*X^(1-2*δ)*T^3*H^N*S^e/Q^2 := by positivity
  calc
    _ = (W*X^(1-2*δ)*T^3*H^N*S^e/Q^2)*(P*(1+2*π*P)^(1/2:ℝ)) := by ring
    _ ≤ (W*X^(1-2*δ)*T^3*H^N*S^e/Q^2)*
        (R^2*((P/R)*(1+2*π*(P/R))^(1/2:ℝ))) :=
      mul_le_mul_of_nonneg_left hphase hfactor
    _ = R^2*(W*X^(1-2*δ)*T^3*H^N*(P/R)*S^e*(1+2*π*(P/R))^(1/2:ℝ)/Q^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (sq_nonneg R)

end DirichletWeylBound.PrincipalOverlapParameters
