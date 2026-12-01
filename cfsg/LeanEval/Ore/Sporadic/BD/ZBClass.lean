module

public import LeanEval.Ore.Sporadic.Local.BA.ZB
public import LeanEval.Ore.Sporadic.Local.BA.Final
public import CFSG.Monster.Existence.MilestoneInputs

/-!
# The 2B class detector: `zB` is `BabyInv 1`, so every `BabyInv 1` involution is conjugate to it
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

/-- The central involution `zB` has order 2. -/
theorem orderOf_zB : orderOf Sporadic.Local.BA.zB = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact Sporadic.Local.BA.zB_mul_self) Sporadic.Local.BA.zB_ne_one

/-- `zB` is in the 2B class (`babyCentOrder 1 = |KB|`) -/
theorem babyInv_one_zB : BabyInv 1 Sporadic.Local.BA.zB := by
  refine ⟨orderOf_zB, ?_⟩
  rw [Sporadic.Local.BA.centralizer_zB, Sporadic.Local.BA.card_KB]
  decide

/-- **2B detector**: an involution with centraliser order `babyCentOrder 1` is conjugate to `zB` -/
theorem isConj_zB_of_babyInv_one {x : B} (hx : BabyInv 1 x) : IsConj x Sporadic.Local.BA.zB :=
  CFSG.Monster.Existence.babyTableIII.2 1 x _ hx babyInv_one_zB

/-- An involution of `B` whose centralizer has order 354883595661213696000 is conjugate to `zB`. -/
theorem isConj_zB_of_card {x : B} (hx : orderOf x = 2)
    (hc : Nat.card (Subgroup.centralizer ({x} : Set B)) = 354883595661213696000) :
    IsConj x Sporadic.Local.BA.zB :=
  isConj_zB_of_babyInv_one ⟨hx, by rw [hc]; decide⟩

end CFSG.LeanEval.Ore.BD
