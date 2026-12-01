module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Main4
public import LeanEval.Ore.Sporadic.MLoc.YLink
public import LeanEval.Ore.Sporadic.Fi24D.ClassId
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp
public import LeanEval.Ore.Sporadic.Fi24.FixCount

/-!
# Base lifts of the order-3 classes: the J-side recognition lemma
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

/-- An element `wordElt w` of order dividing 3 with the fixed-point count of the order-3 class `c` is conjugate to
`rep c`. -/
theorem isConj_rep_of_chain3 (c : Fin 108) (hu : Fi24D.OrdFixUnique c) (n : ℕ) (hc : Fi24D.ordT c = 3)
    (hn : Fi24D.fixT c = n)
    (hn1 : n ≠ 306936) (w : List ℕ) (hw : ∀ l ∈ w, l < 26)
    (h3 : wordElt (w ++ w ++ w) = wordElt [])
    (hfix : fixOK (planeL CFSG.KD.Fi24Net.NW) w n = true) :
    IsConj (Fi24D.rep c) (wordElt w) := by
  have hpow : wordElt w ^ 3 = 1 := by
    rw [wordElt_append, wordElt_append, wordElt_nil] at h3
    rw [pow_three, ← mul_assoc]; exact h3
  have hf := CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound hw hfix
  have hne : wordElt w ≠ 1 := by
    intro h1
    rw [h1] at hf
    simp only [one_smul, Subtype.coe_prop, Nat.card_eq_fintype_card, Fintype.card_subtype_compl] at hf
    simp at hf
    exact hn1 hf.symm
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact Fi24D.isConj_rep_of_ord_fix c hu _ (by rw [hc]; exact orderOf_eq_prime hpow hne) (by rw [hn]; exact hf)


/-- Conjugacy of `rep c` and `wordElt w` from an explicit conjugator word `cw`, checked on the six chain base
points (no fixed-point count). -/
theorem isConj_rep_of_word (c : Fin 108) (cw w : List ℕ) (hcw : ∀ l ∈ cw, l < 26) (hw : ∀ l ∈ w, l < 26)
    (h : ∀ t < 6, evS (cw ++ word c ++ invW cw).reverse cb[t]! = evS w.reverse cb[t]!) :
    IsConj (Fi24D.rep c) (wordElt w) := by
  have hu : ∀ l ∈ cw ++ word c ++ invW cw, l < 26 := by
    intro l hl
    simp only [List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hcw l hl
    · exact word_lt c l hl
    · exact lt26_invW hcw l hl
  have := eq_of_ev hu hw h
  rw [isConj_iff]
  refine ⟨wordElt cw, ?_⟩
  simp only [wordElt_append, wordElt_invW] at this
  have h2 : Fi24D.rep c = wordElt (word c) := rfl
  rw [h2]
  exact this

end CFSG.LeanEval.Ore.M
