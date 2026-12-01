module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.ShortZeroWidthScale

/-- One common positive width cap guarantees the exact short-transform hypotheses for every smaller width. -/
lemma width_bounds {T ε : ℝ} (hT : 1≤T) (hε : 0<ε) (hεcap : ε≤1/2) :
    1≤T^ε ∧ T^ε≤T ∧ (T^ε)^2≤T := by
  have hT0 : 0<T := by linarith
  refine ⟨Real.one_le_rpow hT hε.le,?_,?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (show ε≤1 by linarith)
  · rw [←Real.rpow_natCast (T^ε) 2,←Real.rpow_mul hT0.le]
    simpa only [Real.rpow_one,Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le hT (show ε*(2:ℝ)≤1 by linarith)

/-- The final threshold simultaneously supplies actual physical-height and conductor-height conditions. -/
lemma threshold {q T δ : ℝ} (hq : 1≤q) (hδ : 0<δ) (hT : 32*q^δ≤T) :
    32≤T ∧ 1≤T ∧ 2≤q*T ∧ q^δ≤T := by
  have hpow : 1≤q^δ := Real.one_le_rpow hq hδ.le
  have hT32 : 32≤T := by linarith
  have hT0 : 0≤T := by linarith
  have hqT : T≤q*T := le_mul_of_one_le_left hT0 hq
  exact ⟨hT32,by linarith,by linarith,by linarith⟩

/-- A rapidly small actual complement is absorbed without spending any additional loss exponent. -/
lemma error_le_target {q T η : ℝ} (hq : 1≤q) (hT : 1≤T) (hη : 0<η) :
    (q*T)^(-1:ℝ)≤q^η*T^(1+η) := by
  calc
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_mul_of_one_le_of_one_le hq hT) (by norm_num)
    _ ≤ _ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq hη.le)
      (Real.one_le_rpow hT (by linarith))

end DirichletWeylBound.ShortZeroWidthScale
