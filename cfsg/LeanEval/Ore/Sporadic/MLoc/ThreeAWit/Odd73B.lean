module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd74A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd73JB
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57B

/-!
# `comm_73` for `a = 2`: the swapped commutator of the class-74 pair A
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem pow_73B :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw73B gw73B_even gw73B_lt) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  have hinv : yWordC gw73B gw73B_even gw73B_lt =
      (yWordC gw74A gw74A_even gw74A_lt)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, coe_yWordC, gw73B, gw74A, xw73B, zw73B, xw74A, zw74A, evalWord_append,
      evalWord_yGen_reverse]
    group
  rw [hinv, map_inv, inv_pow, pow_74A, pow_one]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h3

theorem comm_73_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 73) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 23 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 73 23 2 xw73B zw73B (by decide) (by decide) (by decide) (by decide)
    gw73B_even gw73B_lt conj_73B pow_73B

end CFSG.LeanEval.Ore.M
