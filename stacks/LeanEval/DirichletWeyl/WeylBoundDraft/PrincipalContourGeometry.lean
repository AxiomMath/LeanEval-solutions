module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRemainderBudget
import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.PrincipalContourGeometry
open Real

lemma frequency_le {T X Q : ℝ} (hT : 0≤T) (hX : 0<X)
    (hcenter : T/(32*Real.pi)≤X) (hTQ : T≤Q) : T^2/X≤(32*Real.pi)*Q := by
  calc
    _ = (T/X)*T := by ring
    _ ≤ (32*Real.pi)*Q := mul_le_mul (CarrierSelectedRadiusBudget.radius_le hX hcenter) hTQ hT (by positivity)

lemma prefactor_le {T X : ℝ} (hT : 1≤T) (hX : 0<X)
    (hcenter : T/(32*Real.pi)≤X) (hU : 1≤T^2/X) :
    X^(-3/2:ℝ)/T≤CarrierSelectedRemainderBudget.constant := by
  have hT0 : 0<T := by linarith
  calc
    _ = (X^(-3/2:ℝ)*(T/X))/(T^2/X) := by field_simp
    _ ≤ CarrierSelectedRemainderBudget.constant/(T^2/X) :=
      div_le_div_of_nonneg_right (CarrierSelectedRemainderBudget.geometric_le hT hX hcenter) (by positivity)
    _ ≤ _ := div_le_self CarrierSelectedRemainderBudget.constant_pos.le hU

lemma conductor_le {q Q c : ℝ} (hq : 1≤q) (hqQ : q≤Q) (hc : c≤1) : q^(c+1)≤Q^2 := by
  calc
    _ ≤ q^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    _ = q^2 := Real.rpow_two q
    _ ≤ _ := pow_le_pow_left₀ (by linarith) hqQ _

lemma width_le {T Q Δ θ : ℝ} (hT : 0≤T) (hTQ : T≤Q) (hθ : 0≤θ)
    (hΔ : Δ≤T^(θ/2)) : Δ≤Q^(θ/2) :=
  hΔ.trans (Real.rpow_le_rpow hT hTQ (by positivity))

end DirichletWeylBound.PrincipalContourGeometry
