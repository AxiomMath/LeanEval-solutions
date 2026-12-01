module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts2
public import CFSG.HardMathSupport.Dickson.BMRows.M11Holds
public import CFSG.HardMathSupport.Dickson.BMRows.M11Shape

/-!
# `Gmat`: no element of order 13, 17, 19, 29 or 59 commutes with an element of order 11

Every element of order 11 is conjugate to a power of `x11 = gw gen11W0` (`exists_conj_pow_x11`) and
`|C(x11)| = 1045440 = 11 · |M12|` (`card_centralizer_x11_holds`), which is prime to 17, 19, 29, 59.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.BMRows.M11 CFSG.AGLEmbedding.Norton.Gen11

/-- `|C(x)| = 1045440` for every element of order 11 -/
theorem card_cent_eleven {x : Gmat} (hx : orderOf x = 11) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set Gmat)) = 1045440 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨g, j, hg, hj⟩ := exists_conj_pow_x11 hx
  rw [hg, natCard_centralizer_conj', centralizer_pow_eq_of_prime MonsterElevenLocal.orderOf_x11 hj]
  exact card_centralizer_x11_holds

theorem not_commute_eleven {x y : Gmat} {q : ℕ} (hq : q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 29 ∨ q = 59)
    (hx : orderOf x = 11) (hy : orderOf y = q) : x * y ≠ y * x := by
  intro hc
  have hd := orderOf_dvd_card_cent hc
  rw [hy, card_cent_eleven hx] at hd
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd

/-- `NoOrderCommute Gmat 11 q` (the unfolded form of `PairKit.NoOrderCommute`) -/
theorem noOrderCommute_eleven {q : ℕ} (hq : q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 29 ∨ q = 59) :
    ∀ t z : Gmat, orderOf t = 11 → orderOf z = q → t * z ≠ z * t :=
  fun _ _ ht hz => not_commute_eleven hq ht hz

end CFSG.LeanEval.Ore.M.BigPair
