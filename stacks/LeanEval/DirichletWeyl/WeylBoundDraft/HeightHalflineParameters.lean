module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HalflinePrincipalParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightHalflineParameters
open Real HalflinePrincipalParameters

theorem normalized_bound (N : ℕ) {Q T C X P H L δ α η e : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : 0 < C) (hX : 0 < X) (hP : 1 ≤ P) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (he : 0 ≤ e)
    (hXlow : Q^(-L) ≤ X) (hCup : C ≤ Q^L)
    (hXP : X^2*P ≤ 4096*T^6*Q^(3*η)) (hPup : P ≤ Q^(2*L+3))
    (hHup : H ≤ 54*T^3*Q^η) :
    ((C*X)*X^(1-2*δ)*T^3*H^N*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*(1+2*π*P)^(1/2+e))/(Q*C^2) ≤
      4096*54^N*(1+2*π)^(1/2+e)*T^(9+3*N)*Q^(2*L*δ+((N:ℝ)+3)*η+(4*L+3)*α+(2*L+4)*e) := by
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hsmall : X^(-2*δ) ≤ Q^(2*L*δ) := by
    calc
      _ ≤ (Q^(-L))^(-2*δ) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) hXlow (by linarith)
      _ = _ := by rw [← Real.rpow_mul hQ0.le]; congr 1; ring
  have hcpow : C^(2*α) ≤ Q^(2*L*α) := by
    calc
      _ ≤ (Q^L)^(2*α) := Real.rpow_le_rpow hC.le hCup (by positivity)
      _ = _ := by rw [← Real.rpow_mul hQ0.le]; congr 1; ring
  have hppow : P^(α+e) ≤ Q^((2*L+3)*(α+e)) := by
    calc
      _ ≤ (Q^(2*L+3))^(α+e) := Real.rpow_le_rpow hP0.le hPup (by positivity)
      _ = _ := by rw [← Real.rpow_mul hQ0.le]
  have hqpow : Q^(-1-2*α+e) ≤ Q^e := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hh : H^N ≤ 54^N*T^(3*N)*Q^((N:ℝ)*η) := by
    calc
      _ ≤ (54*T^3*Q^η)^N := by gcongr
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hQ0.le]; congr 2; ring
  have hcoeff : ((C*X)*X^(1-2*δ)*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*P^(1/2+e))/(Q*C^2) ≤
      (4096*T^6*Q^(3*η))*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e := by
    rw [normalized_identity hQ0 hC hX hP0]
    gcongr
  have hpow : Q^((N:ℝ)*η)*(Q^(3*η)*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e) =
      Q^(2*L*δ+((N:ℝ)+3)*η+(4*L+3)*α+(2*L+4)*e) := by
    simp only [← Real.rpow_add hQ0]
    congr 1
    ring
  calc
    _ ≤ ((C*X)*X^(1-2*δ)*T^3*H^N*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*
        ((1+2*π)^(1/2+e)*P^(1/2+e)))/(Q*C^2) := by
      gcongr
      exact large_phase_le hP he
    _ = (1+2*π)^(1/2+e)*T^3*H^N*
        (((C*X)*X^(1-2*δ)*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*P^(1/2+e))/(Q*C^2)) := by ring
    _ ≤ (1+2*π)^(1/2+e)*T^3*(54^N*T^(3*N)*Q^((N:ℝ)*η))*
        ((4096*T^6*Q^(3*η))*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e) := by gcongr
    _ = 4096*54^N*(1+2*π)^(1/2+e)*(T^9*T^(3*N))*
        (Q^((N:ℝ)*η)*(Q^(3*η)*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e)) := by ring
    _ = _ := by rw [hpow,← pow_add]

end DirichletWeylBound.HeightHalflineParameters
