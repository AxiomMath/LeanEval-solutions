module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalOverlapParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallPhaseParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightOverlapParameters
open Real PrincipalSmallPhaseParameters

/-- Both actual profile heights have a fixed cubic height majorant. -/
lemma height_le {Q T Y η : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (hY : Y ≤ T^3*Q^η) {μ : Fin 3 → ℝ} (hμ : ∀ i, |μ i| ≤ 16*T^2*Q^η) :
    1+T+Y+(∑ i, |μ i|) ≤ 54*T^3*Q^η := by
  have hpow : 1 ≤ Q^η := Real.one_le_rpow hQ hη
  have hT3 : T ≤ T^3 := by nlinarith [sq_nonneg (T-1)]
  have hT23 : T^2 ≤ T^3 := pow_le_pow_right₀ hT (by norm_num)
  have hscale : T^3 ≤ T^3*Q^η := le_mul_of_one_le_right (by positivity) hpow
  have hsum : ∑ i : Fin 3, |μ i| ≤ 48*T^3*Q^η := by
    calc
      _ ≤ ∑ _i : Fin 3, 16*T^2*Q^η := Finset.sum_le_sum (fun i _ => hμ i)
      _ = 48*T^2*Q^η := by simp;ring
      _ ≤ _ := by gcongr
  linarith

theorem small_bound (N : ℕ) {Q T X P H S W L δ η e : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hX : 0 < X) (hP : 0 ≤ P) (hH : 0 ≤ H) (hS : 0 ≤ S) (_hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (hXlow : Q^(-L) ≤ X) (hXP : X^2*P ≤ Q^(3*η)) (hPup : P ≤ Q^η)
    (hWup : W ≤ Q^2*T^2*Q^η) (hHup : H ≤ 54*T^3*Q^η) (hSup : S ≤ Q^(2*L+1)) :
    W*X^(1-2*δ)*T^3*H^N*P*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 ≤
      (54:ℝ)^N*(1+2*π)*T^(5+3*N)*Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e) := by
  have hQ0 : 0 < Q := by linarith
  have harg := argument_phase_le hQ hX hP hδ hXlow hXP hPup
  have hphase := small_phase_le hQ hP hη hPup
  have hs : S^e ≤ Q^((2*L+1)*e) := by
    calc
      _ ≤ (Q^(2*L+1))^e := Real.rpow_le_rpow hS hSup he
      _ = _ := by rw [← Real.rpow_mul hQ0.le]
  have hh : H^N ≤ 54^N*T^(3*N)*Q^((N:ℝ)*η) := by
    calc
      _ ≤ (54*T^3*Q^η)^N := by gcongr
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hQ0.le]; congr 2; ring
  have hpow : Q^η*Q^(2*L*δ+2*η)*Q^((N:ℝ)*η)*Q^((2*L+1)*e)*Q^η =
      Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e) := by
    rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0,← Real.rpow_add hQ0,← Real.rpow_add hQ0]
    congr 1
    ring
  calc
    _ = W*(X^(1-2*δ)*P)*T^3*H^N*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 := by ring
    _ ≤ (Q^2*T^2*Q^η)*Q^(2*L*δ+2*η)*T^3*(54^N*T^(3*N)*Q^((N:ℝ)*η))*
        Q^((2*L+1)*e)*((1+2*π)*Q^η)/Q^2 := by gcongr
    _ = 54^N*(1+2*π)*(T^2*T^3*T^(3*N))*(Q^η*Q^(2*L*δ+2*η)*Q^((N:ℝ)*η)*Q^((2*L+1)*e)*Q^η) := by
      field_simp
    _ = _ := by rw [hpow,← pow_add,← pow_add]

theorem bound (N : ℕ) {Q T X P H S W L δ η e R : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hX : 0 < X) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (hR : 1 ≤ R) (hXlow : Q^(-L) ≤ X) (hXP : X^2*P ≤ R*Q^(3*η))
    (hPup : P ≤ R*Q^η) (hWup : W ≤ Q^2*T^2*Q^η)
    (hHup : H ≤ 54*T^3*Q^η) (hSup : S ≤ Q^(2*L+1)) :
    W*X^(1-2*δ)*T^3*H^N*P*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 ≤
      R^2*((54:ℝ)^N*(1+2*π)*T^(5+3*N)*Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e)) := by
  have hR0 : 0 < R := by linarith
  have hPR : 0 ≤ P/R := div_nonneg hP hR0.le
  have hPRle : P/R ≤ P := div_le_self hP hR
  have hXP' : X^2*(P/R) ≤ Q^(3*η) := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hR0).mpr (by simpa only [mul_comm] using hXP)
  have hnum := small_bound N hQ hT hX hPR hH hS hW
    hδ hη he hXlow hXP'
    ((div_le_iff₀ hR0).mpr (by simpa only [mul_comm] using hPup)) hWup hHup hSup
  have hphase := PrincipalOverlapParameters.phase_rescale hP hR
  have hfactor : 0 ≤ W*X^(1-2*δ)*T^3*H^N*S^e/Q^2 := by positivity
  calc
    _ = (W*X^(1-2*δ)*T^3*H^N*S^e/Q^2)*(P*(1+2*π*P)^(1/2:ℝ)) := by ring
    _ ≤ (W*X^(1-2*δ)*T^3*H^N*S^e/Q^2)*
        (R^2*((P/R)*(1+2*π*(P/R))^(1/2:ℝ))) :=
      mul_le_mul_of_nonneg_left hphase hfactor
    _ = R^2*(W*X^(1-2*δ)*T^3*H^N*(P/R)*S^e*(1+2*π*(P/R))^(1/2:ℝ)/Q^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (sq_nonneg R)

end DirichletWeylBound.HeightOverlapParameters
