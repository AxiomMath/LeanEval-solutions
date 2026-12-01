module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRadiusBudget
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierCoreFCapScale

lemma outer_radius_le {D R H : ℝ} (hD : 0≤D) (hR : R≤H) : 2*D*R≤2*D*H :=
  mul_le_mul_of_nonneg_left hR (by positivity)

lemma selected_height_positive {T : ℝ} (hT : 64*Real.pi≤T) : 0<T := by
  nlinarith [Real.pi_pos]

lemma selected_conductor_one (q : ℕ) [NeZero q] {T : ℝ} (hT : 64*Real.pi≤T) :
    1≤(q:ℝ)*T := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have ht : 1≤T := by nlinarith [Real.pi_gt_three]
  exact one_le_mul_of_one_le_of_one_le hq ht

end DirichletWeylBound.CarrierCoreFCapScale
