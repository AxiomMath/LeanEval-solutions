module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd87JA
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommAsm

/-!
# `comm_87` for `a = 1`: pair 87A (Monster certificate `LiftC87a`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

/-- `⁅x, z⁆^29 = ζ^1` for the pair 87A (KDense certificate `LiftC87a`). -/
theorem pow_87A :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw87A gw87A_even gw87A_lt) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, pow_one, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 29 (pairsOf gw87A)).flatten =
      mElt (List.replicate 17 (pairsOf yVWord)).flatten := by
    have hg : gw87A = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.gw := rfl
    rw [hg]
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ (by decide) _) (pairsOK_rep _ (by decide) _)
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC87a.eqW
  exact congrArg _ h

theorem comm_87_one : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 87) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 :=
  comm_of_words 87 29 1 xw87A zw87A (by decide) (by decide) (by decide) (by decide)
    gw87A_even gw87A_lt conj_87A pow_87A

end CFSG.LeanEval.Ore.M
