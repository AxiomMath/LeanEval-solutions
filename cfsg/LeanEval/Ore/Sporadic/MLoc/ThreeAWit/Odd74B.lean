module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd74JD
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd74A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57B

/-!
# `comm_74` for `a = 2`: the swapped commutator of pair D (whose `⁅x, z⁆^23 = ζ`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

@[expose] def gw74D : List ℕ := xw74D ++ zw74D ++ xw74D.reverse ++ zw74D.reverse

theorem gw74D_even : gw74D.length % 2 = 0 := by decide
theorem gw74D_lt : ∀ c ∈ gw74D, c < 11 := by decide

theorem pow_74D :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw74D gw74D_even gw74D_lt) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, pow_one, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 23 (pairsOf gw74D)).flatten =
      mElt (List.replicate 17 (pairsOf yVWord)).flatten := by
    have hg : gw74D = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.gw := rfl
    rw [hg]
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ (by decide) _) (pairsOK_rep _ (by decide) _)
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC74d.eqW
  exact congrArg _ h

theorem pow_74S :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw74S gw74S_even gw74S_lt) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  have hinv : yWordC gw74S gw74S_even gw74S_lt =
      (yWordC gw74D gw74D_even gw74D_lt)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, coe_yWordC, gw74S, gw74D, evalWord_append, evalWord_yGen_reverse]
    group
  rw [hinv, map_inv, inv_pow, pow_74D, pow_one]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h3

theorem comm_74_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 74) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 74 23 2 zw74D xw74D (by decide) (by decide) (by decide) (by decide)
    gw74S_even gw74S_lt conj_74S pow_74S

end CFSG.LeanEval.Ore.M
