module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd93A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd93JS
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57B

/-!
# `comm_93` for `a = 1`: the swapped commutator of pair 93A (pair 93S)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem gw93S_inv : yWordC gw93S gw93S_even gw93S_lt = (yWordC gw93A gw93A_even gw93A_lt)⁻¹ := by
  apply Subtype.ext
  have e93S : gw93S = zw93A ++ xw93A ++ zw93A.reverse ++ xw93A.reverse := rfl
  simp only [Subgroup.coe_inv, coe_yWordC]
  rw [e93S, show gw93A = xw93A ++ zw93A ++ xw93A.reverse ++ zw93A.reverse from rfl]
  simp only [evalWord_append, evalWord_yGen_reverse]
  group

/-- `⁅z, x⁆^35 = ζ^1` for the swapped pair. -/
theorem pow_93S :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw93S gw93S_even gw93S_lt) ^ 35 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  have hinv := gw93S_inv
  rw [hinv, map_inv, inv_pow, pow_93A]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_add]
  exact h3

theorem comm_93_one : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 93) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 35 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 :=
  comm_of_words 93 35 1 xw93S zw93S (by decide) (by decide) (by decide) (by decide)
    gw93S_even gw93S_lt conj_93S pow_93S

end CFSG.LeanEval.Ore.M
