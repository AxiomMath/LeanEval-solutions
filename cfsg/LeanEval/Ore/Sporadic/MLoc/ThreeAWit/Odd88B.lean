module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd88A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd88JC
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57B

/-!
# `comm_88` for `a = 2`: the swapped commutator of pair 88Ci (pair 88C)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem gw88C_inv : yWordC gw88C gw88C_even gw88C_lt = (yWordC gw88Ci gw88Ci_even gw88Ci_lt)⁻¹ := by
  apply Subtype.ext
  have e88C : gw88C = zw88Ci ++ xw88Ci ++ zw88Ci.reverse ++ xw88Ci.reverse := rfl
  simp only [Subgroup.coe_inv, coe_yWordC]
  rw [e88C, show gw88Ci = xw88Ci ++ zw88Ci ++ xw88Ci.reverse ++ zw88Ci.reverse from rfl]
  simp only [evalWord_append, evalWord_yGen_reverse]
  group

/-- `⁅z, x⁆^29 = ζ^2` for the swapped pair. -/
theorem pow_88C :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw88C gw88C_even gw88C_lt) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  have hinv := gw88C_inv
  rw [hinv, map_inv, inv_pow, pow_88Ci, pow_one]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h3

theorem comm_88_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 88) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 88 29 2 xw88C zw88C (by decide) (by decide) (by decide) (by decide)
    gw88C_even gw88C_lt conj_88C pow_88C

end CFSG.LeanEval.Ore.M
