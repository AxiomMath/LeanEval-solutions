module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd74JA
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57A

/-!
# `comm_74` for `a = 1`: pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem pow_74A :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw74A gw74A_even gw74A_lt) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, pow_one, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 23 (pairsOf gw74A)).flatten =
      mElt (List.replicate 17 (pairsOf yVWord)).flatten := by
    have hg : gw74A = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.gw := rfl
    rw [hg]
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ (by decide) _) (pairsOK_rep _ (by decide) _)
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74a.eqW
  exact congrArg _ h

theorem comm_74_one : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 74) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 :=
  comm_of_words 74 23 1 xw74A zw74A (by decide) (by decide) (by decide) (by decide)
    gw74A_even gw74A_lt conj_74A pow_74A

end CFSG.LeanEval.Ore.M
