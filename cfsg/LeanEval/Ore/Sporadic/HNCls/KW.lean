module

public import LeanEval.Ore.Sporadic.HNCls.Eval
public import LeanEval.Ore.Sporadic.HNCls.Data
public import LeanEval.Ore.Sporadic.HNCls.Fix

/-!
# HN: the A₁₂ representatives as words, and conjugacy from word identities
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix

/-- the word of `θ(repA j)` -/
@[expose] def kW (j : Fin 43) : List ℕ := unpack (kWP j) (kWn j)

theorem isConj_of_words {K R X : List ℕ} (h : wordPerm (X ++ K) = wordPerm (R ++ X)) :
    IsConj (wordPH K) (wordPH R) := by
  refine isConj_iff.2 ⟨wordPH X, Subtype.ext ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_wordPH]
  rw [wordPerm_append, wordPerm_append] at h
  rw [mul_inv_eq_iff_eq_mul, h]

end CFSG.LeanEval.Ore.HNCls
