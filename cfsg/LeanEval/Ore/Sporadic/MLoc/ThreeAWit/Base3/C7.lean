module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Common
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Cube7

/-!
# Base lift of class 7: `rep 7` is conjugate to `yJ y` and `(yMc y)^3 = 1`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

section C7

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7

theorem yw_even_7 : yw.length % 2 = 0 := by decide

theorem yw_lt_7 : ∀ c ∈ yw, c < 11 := by decide

theorem conj_b3_7 : IsConj (Fi24D.rep 7) (yJ (yWordC yw yw_even_7 yw_lt_7)) := by
  rw [J3A.yJ_chain]
  exact isConj_rep_of_word 7 cw_b3_7
    _ cw_lt_b3_7 lt_b3_7 ev_b3_7

theorem pow_b3_7 :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC yw yw_even_7 yw_lt_7) ^ 3 = 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, ← map_pow, ← mElt_flatten_replicate, map_one]
  have h : mElt (List.replicate 3 (pairsOf yw)).flatten = mElt [] :=
    MWord.mElt_eq_of_wordLin (by decide) (by decide) CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.eqW
  rw [h, mElt_nil, map_one]

/-- the base lift of class 7 -/
theorem base3_7 : ∃ y : ↥(commutator (YGroup 4 4 2)), IsConj (Fi24D.rep 7) (yJ y) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ 3 = 1 :=
  ⟨_, conj_b3_7, pow_b3_7⟩

end C7

end CFSG.LeanEval.Ore.M
