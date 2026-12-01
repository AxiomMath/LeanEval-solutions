module

public import CFSG.Sporadic.HNSchreier.Intrinsic
public import CFSG.Sporadic.HNSchreier.Faithful
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoA

/-!
# Centraliser orders of the order-3 elements of HN
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B.P16

open CFSG.Sporadic.HNSchreier CFSG.Blueprint

/-- transport a centraliser-order property along an isomorphism -/
theorem cent_of_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (x : A) {P : ℕ → Prop}
    (hB : ∀ y : B, orderOf y = 3 → P (Nat.card ↥(Subgroup.centralizer ({y} : Set B))))
    (hx : orderOf x = 3) : P (Nat.card ↥(Subgroup.centralizer ({x} : Set A))) := by
  have := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.natCard_centralizer_mulEquiv e x
  rw [← this]
  exact hB (e x) (by rw [MulEquiv.orderOf_eq]; exact hx)

/-- an element of order 3 of `HN` has centraliser of order `544320` or `29160` -/
theorem hn_three_cent (x : NativeSporadic.HN) (hx : orderOf x = 3) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set NativeSporadic.HN)) = 544320 ∨
      Nat.card ↥(Subgroup.centralizer ({x} : Set NativeSporadic.HN)) = 29160 := by
  refine @cent_of_equiv NativeSporadic.HN ↥JH (inferInstance : Group NativeSporadic.HN) inferInstance
    hnEquivJ x (fun n => n = 544320 ∨ n = 29160) ?_ hx
  intro y hy
  rcases (CFSG.Sporadic.HNSchreier.order_three_classes y).1 hy with h | h
  · exact Or.inl ((card_CJ_of_isConj h).trans card_CJ_s1)
  · exact Or.inr ((card_CJ_of_isConj h).trans card_CJ_s3)

end CFSG.LeanEval.Ore.M3B.P16
