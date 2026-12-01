module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRadiusBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CarrierSelectedRemainderBudget

/-- A fixed positive constant bounds the residual geometric prefactor throughout
the actual selected region, uniformly for all heights at least one. -/
def constant : ℝ := (1/(32*Real.pi))^(-3/2:ℝ)*(32*Real.pi)

lemma constant_pos : 0<constant := by unfold constant;positivity

lemma geometric_le {T X : ℝ} (hT : 1≤T) (hX : 0<X) (hcenter : T/(32*Real.pi)≤X) :
    X^(-3/2:ℝ)*(T/X)≤constant := by
  have hpi : 0<32*Real.pi := by positivity
  have hx : 1/(32*Real.pi)≤X := (div_le_div_of_nonneg_right hT hpi.le).trans hcenter
  have hp : X^(-3/2:ℝ)≤(1/(32*Real.pi))^(-3/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hx (by norm_num)
  exact mul_le_mul hp (CarrierSelectedRadiusBudget.radius_le hX hcenter)
    (div_nonneg (by linarith) hX.le) (by positivity)

end DirichletWeylBound.CarrierSelectedRemainderBudget
