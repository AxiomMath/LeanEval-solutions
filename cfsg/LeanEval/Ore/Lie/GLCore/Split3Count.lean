module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Module.Card
public import Mathlib.FieldTheory.Finiteness

/-!
# Counting / avoidance lemmas for the `q = 3` split lemma

* `exists_notMem_of_sum_lt`: a finite set is not covered by sets whose cardinalities sum to less.
* `exists_avoid_cosets`: a finite vector space is not covered by cosets of subspaces with small total size.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

/-- A finite type is not covered by finitely many subsets of total cardinality `< card`. -/
theorem exists_notMem_of_sum_lt {α : Type*} [Finite α] {ι : Type*} [Fintype ι] (s : ι → Set α)
    (h : ∑ i, Nat.card (s i) < Nat.card α) : ∃ a, ∀ i, a ∉ s i := by
  classical
  haveI := Fintype.ofFinite α
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset α) ⊆ Finset.univ.biUnion (fun i => (s i).toFinset) := by
    intro a _
    obtain ⟨i, hi⟩ := hcon a
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hi⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.univ) (t := fun i => (s i).toFinset)
  have h3 : ∀ i, (s i).toFinset.card = Nat.card (s i) := fun i => by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  simp only [h3, Finset.card_univ] at h1 h2
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- Cardinality of a finite union. -/
theorem card_iUnion_le_sum {α : Type*} [Finite α] {ι : Type*} [Fintype ι] (s : ι → Set α) :
    Nat.card (⋃ i, s i) ≤ ∑ i, Nat.card (s i) := by
  classical
  haveI := Fintype.ofFinite α
  have h1 : (⋃ i, s i).toFinset ⊆ Finset.univ.biUnion (fun i => (s i).toFinset) := by
    intro a ha
    simp only [Set.mem_toFinset, Set.mem_iUnion] at ha
    obtain ⟨i, hi⟩ := ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hi⟩
  have h2 := (Finset.card_le_card h1).trans
    (Finset.card_biUnion_le (s := Finset.univ) (t := fun i => (s i).toFinset))
  have h3 : ∀ i, (s i).toFinset.card = Nat.card (s i) := fun i => by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simpa only [h3] using h2

/-- Monotonicity of `Nat.card` on subsets of a finite type. -/
theorem card_mono {α : Type*} [Finite α] {s t : Set α} (h : s ⊆ t) : Nat.card s ≤ Nat.card t :=
  Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

/-- Cardinality of a union of two sets. -/
theorem card_union_le' {α : Type*} [Finite α] (s t : Set α) :
    Nat.card ↥(s ∪ t) ≤ Nat.card ↥s + Nat.card ↥t := by
  simp only [Nat.card_coe_set_eq]
  exact Set.ncard_union_le s t

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A coset `v + S` has the cardinality of `S`. -/
theorem card_coset (S : Submodule K V) (v : V) :
    Nat.card {x : V | x - v ∈ S} = Nat.card S := by
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨x.1 - v, x.2⟩
      invFun := fun y => ⟨y.1 + v, by simpa using y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }

/-- Cosets-avoidance by counting. -/
theorem exists_avoid_cosets [Finite V] {ι : Type*} [Fintype ι] (S : ι → Submodule K V) (v : ι → V)
    (h : ∑ i, Nat.card (S i) < Nat.card V) : ∃ x : V, ∀ i, x - v i ∉ S i := by
  obtain ⟨x, hx⟩ := exists_notMem_of_sum_lt (fun i => {x : V | x - v i ∈ S i}) (by
    simpa only [card_coset] using h)
  exact ⟨x, fun i => hx i⟩

end CFSG.LeanEval.Ore.GLCore
