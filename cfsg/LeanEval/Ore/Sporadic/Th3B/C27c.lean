module

public import LeanEval.Ore.Sporadic.Th3B.C27b

/-!
# Th, 3B: class 27c, taken as the inverse of the chosen 27b element
-/

public section

namespace CFSG.LeanEval.Ore.Th3B

open CFSG.Sporadic.Th

theorem card_centralizer_inv' {G : Type*} [Group G] (a : G) :
    Nat.card (Subgroup.centralizer ({a⁻¹} : Set G)) = Nat.card (Subgroup.centralizer ({a} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  show x * a⁻¹ = a⁻¹ * x ↔ x * a = a * x
  constructor
  · intro h
    exact ((Commute.inv_right_iff (a := x) (b := a)).1 h).eq
  · intro h
    exact ((Commute.inv_right_iff (a := x) (b := a)).2 (show Commute x a from h)).eq

/-- class `27c` (convention): the inverse of `rep27b` -/
@[expose] noncomputable def rep27cInv : J := (rep27b)⁻¹

theorem orderOf_rep27cInv : orderOf rep27cInv = 27 := by
  show orderOf ((rep27b)⁻¹) = 27
  rw [orderOf_inv]; exact orderOf_rep27b

theorem card_cent_rep27cInv_le : Nat.card (Subgroup.centralizer ({rep27cInv} : Set J)) ≤ 27 := by
  show Nat.card (Subgroup.centralizer ({(rep27b)⁻¹} : Set J)) ≤ 27
  rw [card_centralizer_inv']; exact card_cent_rep27b_le

end CFSG.LeanEval.Ore.Th3B
