module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Fix3
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Cube3

/-!
# Base lift of class 3: `rep 3` is conjugate to `yJ y` and `(yMc y)^3 = 1`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

section C3

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3

theorem yw_even_3 : yw.length % 2 = 0 := by decide

theorem yw_lt_3 : ∀ c ∈ yw, c < 11 := by decide

theorem conj_b3_3 : IsConj (Fi24D.rep 3) (yJ (yWordC yw yw_even_3 yw_lt_3)) := by
  rw [J3A.yJ_chain]
  exact isConj_rep_of_chain3 3 (by decide) 3240 (by decide) (by decide) (by decide) _ lt_b3_3 cube_b3_3
    fix_b3_3

theorem pow_b3_3 :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC yw yw_even_3 yw_lt_3) ^ 3 = 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, ← map_pow, ← mElt_flatten_replicate, map_one]
  have h : mElt (List.replicate 3 (pairsOf yw)).flatten = mElt [] :=
    MWord.mElt_eq_of_wordLin (by decide) (by decide) CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_3.eqW
  rw [h, mElt_nil, map_one]

/-- the base lift of class 3 -/
theorem base3_3 : ∃ y : ↥(commutator (YGroup 4 4 2)), IsConj (Fi24D.rep 3) (yJ y) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess y ^ 3 = 1 :=
  ⟨_, conj_b3_3, pow_b3_3⟩

end C3

end CFSG.LeanEval.Ore.M
