module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57A
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowLift

/-!
# `comm_57` for `a = 2`: the swapped commutator `⁅z, x⁆ = ⁅x, z⁆⁻¹` of pair T0
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Certificates.CosetEnumeration (evalWord_append)
open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

@[expose] def gw57S : List ℕ := zw57PT0 ++ xw57PT0 ++ zw57PT0.reverse ++ xw57PT0.reverse
@[expose] def cw57S : List ℕ := [ 12, 19, 23, 13, 13, 13, 15, 15, 15, 13, 15, 15, 15, 13, 13, 13,
  15, 15, 13, 15, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 11, 9, 9, 11, 11, 11, 11,
  11, 9, 9, 11, 11, 11, 9, 11, 9, 5, 7, 7, 5, 7, 5, 7, 7, 7, 5, 7, 7, 5, 7,
  7, 7, 7, 5, 5, 7, 0, 19, 13, 3, 3, 25 ]

theorem gw57S_even : gw57S.length % 2 = 0 := by decide
theorem gw57S_lt : ∀ c ∈ gw57S, c < 11 := by decide

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1600000 in
theorem conj_57S : IsConj (Fi24D.rep 57) (yJ (yWordC gw57S gw57S_even gw57S_lt)) := by
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.J3A.conj_of_wordEq 57 cw57S gw57S gw57S_even gw57S_lt
    (Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact isConj_iff.2 ⟨c, hc⟩

theorem zeta_cube : zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 3 = 1 := by
  have h := ker_yMc_le CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  obtain ⟨hζ3, -, -, -⟩ := ker_coverHom_yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess h
  rw [← hζ3]; exact pow_orderOf_eq_one _

theorem pow_57S :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw57S gw57S_even gw57S_lt) ^ 17 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 := by
  have hinv : yWordC gw57S gw57S_even gw57S_lt =
      (yWordC gw57PT0 gw57PT0_even gw57PT0_lt)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, coe_yWordC, gw57S, gw57PT0, evalWord_append, evalWord_yGen_reverse]
    group
  rw [hinv, map_inv, inv_pow, pow_57PT0, pow_one]
  have h3 := zeta_cube
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  exact h3

theorem comm_57_two : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 57) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 17 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 2 :=
  comm_of_words 57 17 2 zw57PT0 xw57PT0 (by decide) (by decide) (by decide) (by decide)
    gw57S_even gw57S_lt conj_57S pow_57S

end CFSG.LeanEval.Ore.M
