module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrincipalSmallPhaseParameters
open Real

/-- All three small parameters are chosen before conductor, height and physical scales. -/
theorem exists_parameters {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (N : ℕ) :
    ∃ δ η e : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧ η ≤ 1 ∧ 0 < e ∧ e ≤ 1 ∧
      2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e ≤ ε := by
  let a := min (1/4:ℝ) (ε/(4*L+(N:ℝ)+5))
  have hd : 0 < 4*L+(N:ℝ)+5 := by positivity
  have ha : 0 < a := lt_min (by norm_num) (div_pos hε hd)
  have ha1 : a ≤ 1/4 := min_le_left _ _
  have hae : a*(4*L+(N:ℝ)+5) ≤ ε := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨a,a,a,ha,by linarith,ha,by linarith,ha,by linarith,?_⟩
  nlinarith

/-- The right-line and multiplier conductor exponents cancel exactly. -/
theorem coefficient_identity {Q C X P : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hX : 0 < X) (hP : 0 < P) (δ e : ℝ) :
    (C*X)*X^(1-2*δ)*(C^2*P/Q)^(1+e)*Q^e/(Q*C^2) =
      (C*X)*X^(1-2*δ)*P*(C^2*P)^e/Q^2 := by
  rw [Real.div_rpow (by positivity) hQ.le,Real.rpow_add (by positivity : 0 < C^2*P),
    Real.rpow_add hQ,Real.rpow_one,Real.rpow_one]
  field_simp

/-- The AFE volume bound gives a deliberately coarse, uniform square-root-volume bound. -/
lemma sqrt_volume_le {Q T η V : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (hV : V ≤ Q^3*T^3*Q^η) : Real.sqrt V ≤ Q^2*T^2*Q^η := by
  have hp : 1 ≤ Q^η := Real.one_le_rpow hQ hη
  apply Real.sqrt_le_iff.mpr ⟨by positivity, hV.trans ?_⟩
  calc
    _ ≤ Q^4*T^4*(Q^η)^2 := by gcongr <;> norm_num; nlinarith
    _ = _ := by ring

/-- The tiny-X gain survives the normalized frequency product and small phase constraints. -/
lemma argument_phase_le {Q X P L δ η : ℝ} (hQ : 1 ≤ Q) (hX : 0 < X) (hP : 0 ≤ P)
    (hδ : 0 ≤ δ) (hXlow : Q^(-L) ≤ X) (hXP : X^2*P ≤ Q^(3*η)) (hPup : P ≤ Q^η) :
    X^(1-2*δ)*P ≤ Q^(2*L*δ+2*η) := by
  have hQ0 : 0 < Q := by linarith
  have hsmall : X^(-2*δ) ≤ Q^(2*L*δ) := by
    calc
      _ ≤ (Q^(-L))^(-2*δ) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) hXlow (by linarith)
      _ = _ := by rw [← Real.rpow_mul hQ0.le]; congr 1; ring
  have hxp : X*Real.sqrt P ≤ Q^(3*η/2) := by
    have h := Real.sqrt_le_sqrt hXP
    rw [Real.sqrt_mul (sq_nonneg X),Real.sqrt_sq_eq_abs,abs_of_pos hX,Real.sqrt_eq_rpow (Q^(3*η)),
      ← Real.rpow_mul hQ0.le] at h
    convert h using 1; congr 1; ring
  have hp : Real.sqrt P ≤ Q^(η/2) := by
    have h := Real.sqrt_le_sqrt hPup
    rw [Real.sqrt_eq_rpow (Q^η),← Real.rpow_mul hQ0.le] at h
    convert h using 1; congr 1; ring
  calc
    _ = X^(-2*δ)*(X*Real.sqrt P)*Real.sqrt P := by
      rw [show (1-2*δ:ℝ)=(-2*δ)+1 by ring,Real.rpow_add hX,Real.rpow_one]
      rw [show X^(-2*δ)*(X*Real.sqrt P)*Real.sqrt P = X^(-2*δ)*X*(Real.sqrt P)^2 by ring,Real.sq_sqrt hP]
    _ ≤ Q^(2*L*δ)*Q^(3*η/2)*Q^(η/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0]; congr 1; ring

lemma small_phase_le {Q P η : ℝ} (hQ : 1 ≤ Q) (hP : 0 ≤ P) (hη : 0 ≤ η) (hPup : P ≤ Q^η) :
    (1+2*π*P)^(1/2:ℝ) ≤ (1+2*π)*Q^η := by
  have hp : 1 ≤ Q^η := Real.one_le_rpow hQ hη
  have hπ := Real.pi_pos
  calc
    _ ≤ 1+2*π*P := Real.rpow_le_self_of_one_le (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2*π) hP]) (by norm_num)
    _ ≤ _ := by nlinarith

/-- A fixed derivative order costs a fixed height exponent, independently of epsilon. -/
theorem bound (N : ℕ) {Q T X P H S W L δ η e : ℝ}
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hX : 0 < X) (hP : 0 ≤ P) (hH : 0 ≤ H) (hS : 0 ≤ S) (_hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (he : 0 ≤ e)
    (hXlow : Q^(-L) ≤ X) (hXP : X^2*P ≤ Q^(3*η)) (hPup : P ≤ Q^η)
    (hWup : W ≤ Q^2*T^2*Q^η) (hHup : H ≤ 6*T^3*Q^η) (hSup : S ≤ Q^(2*L+1)) :
    W*X^(1-2*δ)*T^3*H^N*P*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 ≤
      (6:ℝ)^N*(1+2*π)*T^(5+3*N)*Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e) := by
  have hQ0 : 0 < Q := by linarith
  have harg := argument_phase_le hQ hX hP hδ hXlow hXP hPup
  have hphase := small_phase_le hQ hP hη hPup
  have hs : S^e ≤ Q^((2*L+1)*e) := by
    calc
      _ ≤ (Q^(2*L+1))^e := Real.rpow_le_rpow hS hSup he
      _ = _ := by rw [← Real.rpow_mul hQ0.le]
  have hh : H^N ≤ 6^N*T^(3*N)*Q^((N:ℝ)*η) := by
    calc
      _ ≤ (6*T^3*Q^η)^N := by gcongr
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hQ0.le]; congr 2; ring
  have hpow : Q^η*Q^(2*L*δ+2*η)*Q^((N:ℝ)*η)*Q^((2*L+1)*e)*Q^η =
      Q^(2*L*δ+((N:ℝ)+4)*η+(2*L+1)*e) := by
    rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0,← Real.rpow_add hQ0,← Real.rpow_add hQ0]
    congr 1
    ring
  calc
    _ = W*(X^(1-2*δ)*P)*T^3*H^N*S^e*(1+2*π*P)^(1/2:ℝ)/Q^2 := by ring
    _ ≤ (Q^2*T^2*Q^η)*Q^(2*L*δ+2*η)*T^3*(6^N*T^(3*N)*Q^((N:ℝ)*η))*
        Q^((2*L+1)*e)*((1+2*π)*Q^η)/Q^2 := by gcongr
    _ = 6^N*(1+2*π)*(T^2*T^3*T^(3*N))*(Q^η*Q^(2*L*δ+2*η)*Q^((N:ℝ)*η)*Q^((2*L+1)*e)*Q^η) := by
      field_simp
    _ = _ := by rw [hpow,← pow_add,← pow_add]

/-- Uniform height bound for either actual profile once its spatial scale is bounded. -/
lemma height_le {Q T Y η : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (hY : Y ≤ T^3*Q^η) {μ : Fin 3 → ℝ} (hμ : ∀ i, |μ i| ≤ Q^η) :
    1+T+Y+(∑ i, |μ i|) ≤ 6*T^3*Q^η := by
  have hpow : 1 ≤ Q^η := Real.one_le_rpow hQ hη
  have hT3 : T ≤ T^3 := by nlinarith [sq_nonneg (T-1)]
  have hT30 : 0 ≤ T^3 := by positivity
  have hscale : T^3 ≤ T^3*Q^η := le_mul_of_one_le_right hT30 hpow
  have hsum : ∑ i : Fin 3, |μ i| ≤ 3*Q^η := by
    calc
      _ ≤ ∑ i : Fin 3, Q^η := Finset.sum_le_sum (fun i _ => hμ i)
      _ = _ := by simp
  have hfreq : Q^η ≤ T^3*Q^η := le_mul_of_one_le_left (by positivity) (by linarith)
  nlinarith

/-- Exact normalization of a principal estimate, with every profile factor retained. -/
lemma normalized_identity {Q C P : ℝ} (hQ : 0 < Q) (hC : 0 < C) (hP : 0 < P)
    (W X U H D J δ e : ℝ) (N : ℕ) :
    (D*J*W*X^(1-2*δ)*U*H^N*(C^2*P/Q)^(1+e)*Q^e*(1+2*π*P)^(1/2:ℝ))/(Q*C^2) =
      D*J*(W*X^(1-2*δ)*U*H^N*P*(C^2*P)^e*(1+2*π*P)^(1/2:ℝ)/Q^2) := by
  rw [Real.div_rpow (by positivity) hQ.le,Real.rpow_add (by positivity : 0 < C^2*P),
    Real.rpow_add hQ,Real.rpow_one,Real.rpow_one]
  field_simp

end DirichletWeylBound.PrincipalSmallPhaseParameters
