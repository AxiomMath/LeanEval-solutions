module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd93JA
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommAsm

/-!
# `comm_93` for `a = 2`: pair 93A (Monster certificate `LiftC93b`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

/-- `⁅x, z⁆^35 = ζ^2` for the pair 93A (KDense certificate `LiftC93b`). -/
theorem pow_93A :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw93A gw93A_even gw93A_lt) ^ 35 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 35 (pairsOf gw93A)).flatten =
      mElt (List.replicate 34 (pairsOf yVWord)).flatten := by
    have hg : gw93A = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.gw := rfl
    rw [hg]
    have hw := CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.eqW
    have e : CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp.getD 0 ([], []) =
        (CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.l0,
          CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.r0) := by
      simp only [CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.pp,
        List.cons_append, List.nil_append, List.getD_cons_zero]
    rw [e] at hw
    simp only [CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.l0,
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.r0,
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.gp,
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.yvp] at hw
    have hp : PairsOK (pairsOf CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC93b.gw) := by
      decide
    have hq : PairsOK (pairsOf yVWord) := by decide
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ hp _) (pairsOK_rep _ hq _) hw
  rw [h]
  simp only [mElt_flatten_replicate, map_pow, ← pow_mul]

theorem comm_93_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 93) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 35 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 93 35 2 xw93A zw93A (by decide) (by decide) (by decide) (by decide)
    gw93A_even gw93A_lt conj_93A pow_93A

end CFSG.LeanEval.Ore.M
