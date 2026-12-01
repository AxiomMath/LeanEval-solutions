module

public import LeanEval.Ore.Sporadic.B.P7.NoSq
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems
public import CFSG.Monster.Existence.BabyOrder

/-!
# D1 for `B`: no element of order 49

The corpus certificate `localParts_of_certificate` gives `xSeven` and `fSeven`: order 7,
commuting, with `fSeven ∉ ⟨xSeven⟩`.  Since `7³ ∤ |B|`, the Sylow 7-subgroup of `B` is
`C₇ × C₇`, so `B` has no element of order 49.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.P7

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal

theorem not_seven_cube_dvd_card_B : ¬ 7 ^ 3 ∣ Nat.card NativeSporadic.B := by
  rw [CFSG.Monster.Existence.card_nativeB]
  norm_num [CFSG.Open.monsterBabyOrder]

theorem no_order_49_B (z : NativeSporadic.B) : orderOf z ≠ 7 ^ 2 := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have P := localParts_of_certificate
  have hx : orderOf BSeven.xSeven = 7 :=
    orderOf_eq_prime BSeven.bSevenElem_parts.x_pow BSeven.bSevenElem_parts.x_ne
  have hf : orderOf fSeven = 7 := orderOf_eq_prime P.f_pow P.f_ne
  have hind : fSeven ∉ Subgroup.zpowers BSeven.xSeven := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    have h7 : BSeven.xSeven ^ 7 = 1 := BSeven.bSevenElem_parts.x_pow
    have e1 : BSeven.xSeven ^ k = BSeven.xSeven ^ (k % ((7 : ℕ) : ℤ)) := zpow_eq_zpow_emod' k h7
    have e2 : ((k % 7).toNat : ℤ) = k % ((7 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hlt : (k % 7).toNat < 7 := by
      have := Int.emod_lt_of_pos k (show (0 : ℤ) < 7 by norm_num)
      omega
    exact P.f_ne_pow _ hlt (by rw [← hk, e1, ← e2, zpow_natCast])
  exact no_order_sq_of_elementary not_seven_cube_dvd_card_B hx hf P.f_x.symm hind z

end CFSG.LeanEval.Ore.P7
