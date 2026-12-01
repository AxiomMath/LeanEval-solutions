module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Transfer of the 60-class data from `J DD` to the native carrier
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

theorem card_centralizer_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nat.card ↥(Subgroup.centralizer ({e x} : Set H)) = Nat.card ↥(Subgroup.centralizer ({x} : Set G)) := by
  apply Nat.card_congr
  refine
    { toFun := fun g => ⟨e.symm g.1, ?_⟩
      invFun := fun g => ⟨e g.1, ?_⟩
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  · have := g.2
    rw [Subgroup.mem_centralizer_iff] at this ⊢
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    have := this (e x) rfl
    apply e.injective
    simpa using this
  · have := g.2
    rw [Subgroup.mem_centralizer_iff] at this ⊢
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    have := this x rfl
    simp [← map_mul, this]

theorem card_centralizer_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H) (y : H) :
    Nat.card ↥(Subgroup.centralizer ({e.symm y} : Set G)) = Nat.card ↥(Subgroup.centralizer ({y} : Set H)) :=
  card_centralizer_map e.symm y

theorem isConj_of_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x y : H}
    (h : IsConj (e.symm x) (e.symm y)) : IsConj x y := by
  have := e.toMonoidHom.map_isConj h
  simp at this
  exact isConj_iff.2 this

theorem comm_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H) {y : H}
    (hy : y ∈ commutatorSet H) : e.symm y ∈ commutatorSet G := by
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 hy
  exact mem_commutatorSet_iff.2 ⟨e.symm a, e.symm b, by rw [← map_commutatorElement, hab]⟩

theorem orderOf_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H) (y : H) :
    orderOf (e.symm y) = orderOf y := MulEquiv.orderOf_eq e.symm y

theorem orderOf_eq_of_isConj {G : Type*} [Group G] {x g : G} (h : IsConj x g) :
    orderOf g = orderOf x := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x

theorem assemble {G H : Type*} [Group G] [Group H] (e : G ≃* H) (r : Fin 60 → H) (c : Fin 60 → ℕ)
    (hc : ∀ i, 0 < c i)
    (hcent : ∀ i, Nat.card ↥(Subgroup.centralizer ({r i} : Set H)) ≤ c i)
    (hnc : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hsum : 42305421312000 ≤ ∑ i, 42305421312000 / c i)
    (hcomm : ∀ i, r i ∈ commutatorSet H) :
    ∃ (r' : Fin 60 → G) (c' : Fin 60 → ℕ),
      (∀ i, 0 < c' i) ∧ (∀ i, Nat.card (Subgroup.centralizer {r' i}) ≤ c' i) ∧
      (∀ i j, i ≠ j → ¬ IsConj (r' i) (r' j)) ∧
      42305421312000 ≤ ∑ i, 42305421312000 / c' i ∧
      (∀ i, r' i ∈ commutatorSet G) := by
  refine ⟨fun i => e.symm (r i), c, hc, fun i => ?_, fun i j hij h => ?_, hsum, fun i => ?_⟩
  · rw [card_centralizer_map e.symm (r i)]; exact hcent i
  · have := e.toMonoidHom.map_isConj h
    simp at this
    exact hnc i j hij (isConj_iff.2 this)
  · obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 (hcomm i)
    exact mem_commutatorSet_iff.2 ⟨e.symm a, e.symm b, by rw [← map_commutatorElement, hab]⟩

end CFSG.LeanEval.Ore.Co2M
