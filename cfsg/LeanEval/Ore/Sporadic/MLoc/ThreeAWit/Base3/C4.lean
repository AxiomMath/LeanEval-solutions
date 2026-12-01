module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Common
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Cube4

/-!
# Base lift of class 4: `rep 4` is conjugate to `yJ y` and `(yMc y)^3 = 1`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

section C4

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4

theorem yw_even_4 : yw.length % 2 = 0 := by decide

theorem yw_lt_4 : ∀ c ∈ yw, c < 11 := by decide

theorem conj_b3_4 : IsConj (Fi24D.rep 4) (yJ (yWordC yw yw_even_4 yw_lt_4)) := by
  rw [J3A.yJ_chain]
  exact isConj_rep_of_word 4 [17, 11, 21, 15, 9, 3, 5, 7, 5, 5, 7, 5, 5, 7, 5, 5, 7, 5, 5, 7, 7, 5, 7, 7, 5, 11, 9, 9, 9, 11, 11, 11, 9, 9, 11, 9, 9, 9, 11, 9, 9, 9, 15, 13, 15, 15, 15, 13, 13, 13, 15, 13, 15, 13, 13, 13, 13, 15, 13, 13, 18, 21, 12]
    _ (by decide) lt_b3_4 (by decide +kernel)

theorem pow_b3_4 :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC yw yw_even_4 yw_lt_4) ^ 3 = 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, ← map_pow, ← mElt_flatten_replicate, map_one]
  have h : mElt (List.replicate 3 (pairsOf yw)).flatten = mElt [] :=
    MWord.mElt_eq_of_wordLin (by decide) (by decide) CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_4.eqW
  rw [h, mElt_nil, map_one]

/-- the base lift of class 4 -/
theorem base3_4 : ∃ y : ↥(commutator (YGroup 4 4 2)), IsConj (Fi24D.rep 4) (yJ y) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ 3 = 1 :=
  ⟨_, conj_b3_4, pow_b3_4⟩

end C4

end CFSG.LeanEval.Ore.M
