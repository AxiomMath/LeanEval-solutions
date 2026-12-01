module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd87A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd87JS
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57B

/-!
# `comm_87` for `a = 2`: the swapped commutator of pair 87A (pair 87S)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem gw87S_inv : yWordC gw87S gw87S_even gw87S_lt = (yWordC gw87A gw87A_even gw87A_lt)⁻¹ := by
  apply Subtype.ext
  have e87S : gw87S = zw87A ++ xw87A ++ zw87A.reverse ++ xw87A.reverse := rfl
  simp only [Subgroup.coe_inv, coe_yWordC]
  rw [e87S, show gw87A = xw87A ++ zw87A ++ xw87A.reverse ++ zw87A.reverse from rfl]
  simp only [evalWord_append, evalWord_yGen_reverse]
  group

/-- `⁅z, x⁆^29 = ζ^2` for the swapped pair. -/
theorem pow_87S :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw87S gw87S_even gw87S_lt) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  have hinv := gw87S_inv
  rw [hinv, map_inv, inv_pow, pow_87A, pow_one]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h3

theorem comm_87_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 87) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 29 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 87 29 2 xw87S zw87S (by decide) (by decide) (by decide) (by decide)
    gw87S_even gw87S_lt conj_87S pow_87S

end CFSG.LeanEval.Ore.M
