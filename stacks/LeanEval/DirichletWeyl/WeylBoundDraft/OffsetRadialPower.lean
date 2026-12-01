module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.OffsetRadialPower

lemma bound {H B : ℝ} (hH : 1≤H) (hB : 0≤B) (y : ℝ) (N : ℕ) :
    B/(H+|y|)^N≤(2^N*B)*(1+H+|y|)^(-((N:ℕ):ℝ)) := by
  have hH0 : 0<H := lt_of_lt_of_le zero_lt_one hH
  rw [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0<(H+|y|)^N) (by positivity : 0<(1+H+|y|)^N)).mpr
  calc
    _ ≤ B*(2*(H+|y|))^N := by gcongr;linarith [abs_nonneg y]
    _ = _ := by rw [mul_pow];ring

end DirichletWeylBound.OffsetRadialPower
