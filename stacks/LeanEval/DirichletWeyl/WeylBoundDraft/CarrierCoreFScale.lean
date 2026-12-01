module
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierCoreFScale

lemma phase_norm {σ U : ℝ} (hσ : σ^2=1) (hU : 0≤U) :
    |2*Real.pi*σ*U|=2*Real.pi*U := by
  have hs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos Real.pi_pos,hs,abs_of_nonneg hU,mul_one]

lemma phase_ge {σ U : ℝ} (hσ : σ^2=1) (hU : 1≤U) : 1≤|2*Real.pi*σ*U| := by
  rw [phase_norm hσ (by linarith)]
  nlinarith [Real.pi_gt_three]

lemma radius_scale {T X D σ : ℝ} (hT : 0<T) (hX : 0<X) (hD : 0≤D)
    (hσ : σ^2=1) :
    (2*D*(T/X))/(1+|2*Real.pi*σ*(T^2/X)|)≤2*D/T := by
  have hU : 0<T^2/X := by positivity
  have hp : T^2/X≤1+|2*Real.pi*σ*(T^2/X)| := by
    rw [phase_norm hσ hU.le]
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ (2*D*(T/X))/(T^2/X) := div_le_div_of_nonneg_left (by positivity) hU hp
    _ = 2*D/T := by field_simp

end DirichletWeylBound.CarrierCoreFScale
