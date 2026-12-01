module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CarrierSelectedRadiusBudget

/-- The actual selected physical center supplies a fixed upper bound on the radius. -/
lemma radius_le {T X : ℝ} (hX : 0<X) (hcenter : T/(32*Real.pi)≤X) :
    T/X≤32*Real.pi := by
  apply (div_le_iff₀ hX).mpr
  have hpi : 0<32*Real.pi := by positivity
  have h := (div_le_iff₀ hpi).mp hcenter
  nlinarith

/-- The compact remainder needs only selected-center geometry and a fixed small d. -/
lemma small_radius {T X d : ℝ} (hX : 0<X) (hd : 0≤d)
    (hsmall : 64*Real.pi*d≤1) (hcenter : T/(32*Real.pi)≤X) :
    d*(T/X)≤1/2 := by
  have h := mul_le_mul_of_nonneg_left (radius_le hX hcenter) hd
  nlinarith

end DirichletWeylBound.CarrierSelectedRadiusBudget
