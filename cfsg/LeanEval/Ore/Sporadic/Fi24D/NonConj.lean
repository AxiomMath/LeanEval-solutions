module

public import LeanEval.Ore.Sporadic.Fi24D.FixFacts
public import LeanEval.Ore.Sporadic.Fi24D.Orders

/-!
# Fi24-D: pairwise non-conjugacy of the representatives

Proved: classes with different fixed-point counts (`fixc`) are non-conjugate.
Element orders come from `Orders.lean` (kernel-checked).  The remaining pairs are settled in `NonConjAll.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


/-- Elements with different numbers of fixed points in a group action are not conjugate. -/
theorem nonconj_of_fix_ne_aux {G α : Type*} [Group G] [MulAction G α] {g h : G}
    (hne : Nat.card {x : α // g • x = x} ≠ Nat.card {x : α // h • x = x}) : ¬ IsConj g h := by
  intro hc
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  apply hne
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm c) fun x => ?_)
  simp only [MulAction.toPerm_apply]
  have key : (c * g * c⁻¹) • (c • x) = c • (g • x) := by
    rw [← mul_smul, ← mul_smul]; congr 1; group
  rw [key]
  exact (smul_left_cancel_iff c).symm

/-- Conjugate elements have the same order. -/
theorem orderOf_eq_of_isConj_aux {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hs : SemiconjBy c a b := by
    unfold SemiconjBy; rw [← hc]; group
  exact hs.orderOf_eq

/-- Elements of `J` with different numbers of fixed points on the `306936` points are not conjugate. -/
theorem nonconj_of_fix_ne {g h : J}
    (hne : Nat.card {x : Fin 306936 // g • x = x} ≠ Nat.card {x : Fin 306936 // h • x = x}) :
    ¬ IsConj g h := nonconj_of_fix_ne_aux hne

end CFSG.LeanEval.Ore.Fi24D
