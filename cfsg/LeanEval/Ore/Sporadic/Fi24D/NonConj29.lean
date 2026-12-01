module

public import LeanEval.Ore.Sporadic.Fi24D.Cent
public import LeanEval.Ore.Sporadic.Fi24D.Orders
public import LeanEval.Ore.Sporadic.Fi24D.EvalGrp
public import LeanEval.Ore.Sporadic.Rank.NotInv

/-!
# Fi24-D: `29a ≁ 29b` by Sylow arithmetic

`rep 88 = rep 87 ^ 2` and `29 ∥ |Fi24'|` with `|C(rep 87)| = 29`: the unique admissible index
`e = 14` has `2 ^ 14 ≡ -1 (mod 29)`, so no element conjugates `rep 87` to its square.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The representative of class 88 is the square of the representative of class 87. -/
theorem rep88_eq : rep 88 = rep 87 ^ 2 := by
  have : word 88 = word 87 ++ word 87 := by decide +kernel
  rw [rep, this, wordElt_append, pow_two]; rfl

/-- The representatives of classes 87 and 88 are not conjugate. -/
theorem nonconj_87_88 : ¬ IsConj (rep 87) (rep 88) := by
  rw [rep88_eq]
  have hord : orderOf (rep 87) = 29 := by
    rw [rep_orderOf]; decide +kernel
  have h29 : 29 ∣ Nat.card (Subgroup.centralizer {rep 87}) := by
    rw [← hord]; exact CFSG.LeanEval.Ore.Cyclic.orderOf_dvd_card_centralizer_of_commute (Commute.refl _)
  have hle : Nat.card (Subgroup.centralizer {rep 87}) ≤ 29 := by
    have := cent_le 87
    have h2 : cenT 87 = 29 := by decide +kernel
    omega
  have hc : Nat.card (Subgroup.centralizer {rep 87}) = 29 :=
    le_antisymm hle (Nat.le_of_dvd Nat.card_pos h29)
  refine CFSG.LeanEval.Ore.Rank.not_isConj_pow_of_arith (by decide +kernel : Nat.Prime 29) hord ?_ hc ?_
  · rw [card_J]; decide +kernel
  · rw [card_J]; decide +kernel

end CFSG.LeanEval.Ore.Fi24D
