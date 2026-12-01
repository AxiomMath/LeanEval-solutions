module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.InteriorShiftLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HeightFrequencyNormalization
open Real

/-- The actual frequency range mu_i <= 16*T^2*Q^eta has product bound4096*T^6*Q^(3eta).
The height exponent remains fixed before epsilon and the interior contour choice. -/
theorem exists_base_parameters (K : ℝ) (hK : 0 ≤ K) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧
      ∀ Q T X P H : ℝ, 1 ≤ Q → 1 ≤ T → T ≤ Q → 0 < X → 0 ≤ P → 0 ≤ H →
      Q^(-K) ≤ X → X ≤ T^2*Q^η → X^2*P ≤ 4096*T^6*Q^(3*η) → H ≤ 54*T^2*Q^η →
      T^(1+2*δ)*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^N ≤
        2*4096^2*54^N*T^(15+2*N)*Q^ε := by
  let δ := InteriorShiftLoss.shift (ε/2) K
  let η := ε/(2*((N:ℝ)+6))
  have hδ : 0 < δ := InteriorShiftLoss.shift_pos (by positivity) hK
  have hη : 0 < η := by dsimp [η]; positivity
  have hbudget : ((N:ℝ)+6)*η = ε/2 := by dsimp [η]; field_simp
  refine ⟨δ,η,hδ,InteriorShiftLoss.shift_lt_half _ _,hη,?_⟩
  intro Q T X P H hQ hT hTQ hX hP hH hXlow hXup hprod hHup
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hpow : 1≤Q^(3*η) := Real.one_le_rpow hQ (by positivity)
  have hT6 : 1≤T^6 := one_le_pow₀ hT
  have hDscale : Q^(3*η)≤4096*T^6*Q^(3*η) := by
    apply le_mul_of_one_le_left (by positivity)
    nlinarith
  have hD : 1≤4096*T^6*Q^(3*η) := hpow.trans hDscale
  have hη3 : Q^η ≤ Q^(3*η) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hXup' : X ≤ T^2*(4096*T^6*Q^(3*η)) :=
    hXup.trans (mul_le_mul_of_nonneg_left (hη3.trans hDscale) (sq_nonneg _))
  have hfactor := NonoscillatoryParameters.low_height_factor_le hX.le hP hT hD hprod hXup'
  have hshift : X^(1-2*δ)*T^(1+2*δ) ≤ X*T*Q^(ε/2) :=
    InteriorShiftLoss.chosen_power_loss (by positivity) hK hQ hT hTQ hX hXlow
  have hXsplit : X^(2-2*δ) = X*X^(1-2*δ) := by
    rw [show (2:ℝ)-2*δ=1+(1-2*δ) by ring,Real.rpow_add hX,Real.rpow_one]
  calc
    _ = (X^(1-2*δ)*T^(1+2*δ))*(X*Real.sqrt P*Real.sqrt (1+P)*H^N) := by rw [hXsplit]; ring
    _ ≤ (X*T*Q^(ε/2))*(X*Real.sqrt P*Real.sqrt (1+P)*H^N) :=
      mul_le_mul_of_nonneg_right hshift (by positivity)
    _ = (T*Q^(ε/2)*H^N)*(X^2*Real.sqrt P*Real.sqrt (1+P)) := by ring
    _ ≤ (T*Q^(ε/2)*H^N)*(2*T^2*(4096*T^6*Q^(3*η))^2) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ ≤ (T*Q^(ε/2)*(54*T^2*Q^η)^N)*(2*T^2*(4096*T^6*Q^(3*η))^2) := by gcongr
    _ = 2*4096^2*54^N*T^(15+2*N)*Q^(ε/2+((N:ℝ)+6)*η) := by
      simp only [mul_pow]
      rw [← Real.rpow_mul_natCast hQ0.le,← Real.rpow_mul_natCast hQ0.le]
      have hQpow : Q^(ε/2)*Q^(η*(N:ℝ))*Q^((3*η)*(2:ℝ)) = Q^(ε/2+((N:ℝ)+6)*η) := by
        rw [← Real.rpow_add hQ0,← Real.rpow_add hQ0]
        congr 1
        ring
      calc
        _ = (2*4096^2*54^N*T^(15+2*N))*(Q^(ε/2)*Q^(η*(N:ℝ))*Q^((3*η)*(2:ℝ))) := by
          simp only [pow_add,pow_mul]
          ring_nf
        _ = _ := by rw [hQpow]
    _ = _ := by rw [hbudget,show ε/2+ε/2=ε by ring]

/-- All epsilon powers of the physical scale product and the spectral phase
are absorbed with a parameter chosen before the conductor and height. -/
theorem exists_parameters (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η e : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧ 0 < e ∧ e ≤ 1 ∧
      ∀ Q T X P H S : ℝ, 1 ≤ Q → 1 ≤ T → T ≤ Q → 0 < X → 0 ≤ P → 0 ≤ H → 0 ≤ S →
      Q^(-K) ≤ X → X ≤ T^2*Q^η → X^2*P ≤ 4096*T^6*Q^(3*η) → H ≤ 54*T^2*Q^η →
      S*(1+P) ≤ Q^J →
      T^(1+2*δ)*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^N*S^e*(1+P)^e ≤
        2*4096^2*54^N*T^(15+2*N)*Q^ε := by
  obtain ⟨δ,η,hδ,hδ1,hη,hbase⟩ := exists_base_parameters K hK N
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
    _ ≤ (2*4096^2*54^N*T^(15+2*N)*Q^(ε/2))*Q^(ε/2) := mul_le_mul hb hloss (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hQ0,show ε/2+ε/2=ε by ring]

end DirichletWeylBound.HeightFrequencyNormalization
