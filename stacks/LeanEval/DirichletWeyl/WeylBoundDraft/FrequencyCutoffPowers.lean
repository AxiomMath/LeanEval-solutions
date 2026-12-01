module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real
namespace DirichletWeylBound.FrequencyCutoffPowers

/-- Cutoff order is selected before the variable base. -/
theorem exists_order (a B : ℝ) : ∃M : ℕ,a+B≤2*(M:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_ge ((a+B)/2)
  exact ⟨M,by linarith only [hM]⟩

lemma saving {q a B : ℝ} {M : ℕ} (hq : 1≤q) (hM : a+B≤2*(M:ℝ)) :
    q^a*(q^(M:ℝ))⁻¹^2≤q^(-B) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have he : q^a*(q^(M:ℝ))⁻¹^2=q^(a-2*(M:ℝ)) := by
    rw [← Real.rpow_neg_one,← Real.rpow_mul hq0.le,← Real.rpow_mul_natCast hq0.le,← Real.rpow_add hq0]
    congr 1
    ring
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [hM])

end DirichletWeylBound.FrequencyCutoffPowers
