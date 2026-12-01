module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.NaturalTailPowers

lemma exists_order (a : ℕ) (B : ℝ) : ∃ M : ℕ, (a:ℝ)+B≤M := exists_nat_ge _

lemma saving {Q B : ℝ} {a M : ℕ} (hQ : 1≤Q) (hM : (a:ℝ)+B≤M) :
    Q^a/Q^M≤Q^(-B) := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  rw [← Real.rpow_natCast Q a,← Real.rpow_natCast Q M,← Real.rpow_sub hQ0]
  exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hM])

end DirichletWeylBound.NaturalTailPowers
