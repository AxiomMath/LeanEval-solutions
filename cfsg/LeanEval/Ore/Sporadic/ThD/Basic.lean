module

public import CFSG.Blueprint.NativeSporadic
public import LeanEval.Ore.Sporadic.ThD.Defs
public import LeanEval.Ore.Sporadic.ThD.Rank
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Th, Ore: shared definitions for the class-data assembly
-/

public section

namespace CFSG.LeanEval.Ore.ThD

/-- the carrier of `Th` (definitionally `Carrier .Th`) -/
abbrev ThG : Type := CFSG.Blueprint.NativeSporadic.Th

/-- the representative lemma shape: an element of order `ord i` with centraliser of order `≤ cc i` -/
@[expose] abbrev RepSpec (i : Fin 48) (r : ThG) : Prop :=
  orderOf r = ord i ∧ Nat.card (Subgroup.centralizer {r}) ≤ cc i ∧
    ∀ p ∈ rkTab i, fixRkN r p.1 = p.2

/-- the rank field is vacuous when `rkTab i = none` -/
theorem RepSpec.of_none {i : Fin 48} {r : ThG} (hn : rkTab i = [])
    (h : orderOf r = ord i ∧ Nat.card (Subgroup.centralizer {r}) ≤ cc i) : RepSpec i r :=
  ⟨h.1, h.2, fun p hp => by rw [hn] at hp; exact absurd hp (by simp)⟩

/-- the representative lemma shape: some element satisfies `RepSpec` -/
@[expose] def HasRep (i : Fin 48) : Prop :=
  ∃ r : ThG, RepSpec i r

theorem orderOf_eq_of_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective a).symm

theorem card_centralizer_inv {G : Type*} [Group G] (a : G) :
    Nat.card (Subgroup.centralizer ({a⁻¹} : Set G)) = Nat.card (Subgroup.centralizer ({a} : Set G)) := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  show x * a⁻¹ = a⁻¹ * x ↔ x * a = a * x
  constructor
  · intro h
    have := (Commute.inv_right_iff (a := x) (b := a)).1 h
    exact this.eq
  · intro h
    exact ((Commute.inv_right_iff (a := x) (b := a)).2 (show Commute x a from h)).eq

end CFSG.LeanEval.Ore.ThD
