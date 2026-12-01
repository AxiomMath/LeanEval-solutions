module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalflinePrincipalParameters
open Real

/-- Every loss is selected before the conductor; the principal line is 1/2+alpha. -/
theorem exists_parameters {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (N : ℕ) :
    ∃ δ α η e : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < α ∧ α < 1/2 ∧
      0 < η ∧ η ≤ 1 ∧ 0 < e ∧ e ≤ 1 ∧
      2*L*δ+((N:ℝ)+3)*η+(4*L+3)*α+(2*L+4)*e ≤ ε := by
  let a := min (1/16:ℝ) (ε/(8*L+(N:ℝ)+12))
  have hd : 0 < 8*L+(N:ℝ)+12 := by positivity
  have ha : 0 < a := lt_min (by norm_num) (div_pos hε hd)
  have ha1 : a ≤ 1/16 := min_le_left _ _
  have hae : a*(8*L+(N:ℝ)+12) ≤ ε := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨a,a,a,a,ha,by linarith,ha,by linarith,ha,by linarith,ha,by linarith,?_⟩
  nlinarith

/-- Exact half-line normalization: the full scale factor has no residual C sqrt(P). -/
theorem normalized_identity {Q C X P : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hX : 0 < X) (hP : 0 < P) (δ α e : ℝ) :
    ((C*X)*X^(1-2*δ)*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*P^(1/2+e))/(Q*C^2) =
      (X^2*P)*X^(-2*δ)*C^(2*α)*P^(α+e)*Q^(-1-2*α+e) := by
  have hXpow : X^(1-2*δ) = X*X^(-2*δ) := by
    rw [show (1-2*δ:ℝ)=1+(-2*δ) by ring,Real.rpow_add hX,Real.rpow_one]
  have hCp : (C^2)^(1-(1/2-α)) = C*C^(2*α) := by
    rw [← Real.rpow_natCast C 2,← Real.rpow_mul hC.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(1-(1/2-α)) = 1+2*α by ring,Real.rpow_add hC,Real.rpow_one]
  have hPp : P^(1-(1/2-α))*P^(1/2+e) = P*P^(α+e) := by
    rw [← Real.rpow_add hP,show (1-(1/2-α))+(1/2+e) = 1+(α+e) by ring,
      Real.rpow_add hP,Real.rpow_one]
  have hQp : Q^((1/2-α)+e)/Q^(1-(1/2-α))/Q = Q^(-1-2*α+e) := by
    calc
      _ = Q^((1/2-α)+e-(1-(1/2-α)))/Q := by
        congr 1
        exact (Real.rpow_sub hQ _ _).symm
      _ = Q^(((1/2-α)+e-(1-(1/2-α)))-1) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub hQ ((1/2-α)+e-(1-(1/2-α))) 1).symm
      _ = _ := by congr 1; ring
  rw [hXpow,Real.div_rpow (by positivity) hQ.le,Real.mul_rpow (sq_nonneg C) hP.le,hCp]
  calc
    _ = (X^2*C^(2*α)*X^(-2*δ))*(P^(1-(1/2-α))*P^(1/2+e))*(Q^((1/2-α)+e)/Q^(1-(1/2-α))/Q) := by field_simp
    _ = _ := by rw [hPp,hQp]; ring

lemma large_phase_le {P e : ℝ} (hP : 1 ≤ P) (he : 0 ≤ e) :
    (1+2*π*P)^(1/2+e) ≤ (1+2*π)^(1/2+e)*P^(1/2+e) := by
  calc
    _ ≤ ((1+2*π)*P)^(1/2+e) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    _ = _ := Real.mul_rpow (by positivity) (by linarith)

/-- Polynomial modulus and physical-frequency ranges absorb every small power;
N true spatial jets have a fixed height cost 3+3N. -/
theorem normalized_bound (N : ℕ) {Q T C X P H L δ α η e : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : 0 < C) (hX : 0 < X) (hP : 1 ≤ P) (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (he : 0 ≤ e)
    (hXlow : Q^(-L) ≤ X) (hCup : C ≤ Q^L)
    (hXP : X^2*P ≤ Q^(3*η)) (hPup : P ≤ Q^(2*L+3))
    (hHup : H ≤ 6*T^3*Q^η) :
    ((C*X)*X^(1-2*δ)*T^3*H^N*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*(1+2*π*P)^(1/2+e))/(Q*C^2) ≤
      6^N*(1+2*π)^(1/2+e)*T^(3+3*N)*Q^(2*L*δ+((N:ℝ)+3)*η+(4*L+3)*α+(2*L+4)*e) := by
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
  have hh : H^N ≤ 6^N*T^(3*N)*Q^((N:ℝ)*η) := by
    calc
      _ ≤ (6*T^3*Q^η)^N := by gcongr
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hQ0.le]; congr 2; ring
  have hcoeff : ((C*X)*X^(1-2*δ)*(C^2*P/Q)^(1-(1/2-α))*Q^((1/2-α)+e)*P^(1/2+e))/(Q*C^2) ≤
      Q^(3*η)*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e := by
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
    _ ≤ (1+2*π)^(1/2+e)*T^3*(6^N*T^(3*N)*Q^((N:ℝ)*η))*
        (Q^(3*η)*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e) := by gcongr
    _ = 6^N*(1+2*π)^(1/2+e)*(T^3*T^(3*N))*
        (Q^((N:ℝ)*η)*(Q^(3*η)*Q^(2*L*δ)*Q^(2*L*α)*Q^((2*L+3)*(α+e))*Q^e)) := by ring
    _ = _ := by rw [hpow,← pow_add]

end DirichletWeylBound.HalflinePrincipalParameters
