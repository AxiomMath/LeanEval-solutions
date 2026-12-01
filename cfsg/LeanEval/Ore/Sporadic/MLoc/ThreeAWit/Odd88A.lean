module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd88JCi
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommAsm

/-!
# `comm_88` for `a = 1`: pair 88Ci (Monster certificate `LiftC88i`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

/-- `⁅x, z⁆^29 = ζ^1` for the pair 88Ci (KDense certificate `LiftC88i`). -/
theorem pow_88Ci :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw88Ci gw88Ci_even gw88Ci_lt) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, pow_one, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 29 (pairsOf gw88Ci)).flatten =
      mElt (List.replicate 17 (pairsOf yVWord)).flatten := by
    have hg : gw88Ci = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.gw := rfl
    rw [hg]
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ (by decide) _) (pairsOK_rep _ (by decide) _)
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC88i.eqW
  exact congrArg _ h

theorem comm_88_one : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 88) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 :=
  comm_of_words 88 29 1 xw88Ci zw88Ci (by decide) (by decide) (by decide) (by decide)
    gw88Ci_even gw88Ci_lt conj_88Ci pow_88Ci

end CFSG.LeanEval.Ore.M
