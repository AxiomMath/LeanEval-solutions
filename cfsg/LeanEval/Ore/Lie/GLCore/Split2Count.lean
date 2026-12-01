module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Finset.Card

/-!
# split_two: counting lemmas over `𝔽₂`

* `exists_not_mem_of_sum_lt`: a finite set is not covered by sets whose total size is smaller.
* `AffLE S d`: `S` is contained in a translate of a subspace of dimension `≤ d`; then `|S| ≤ 2^d`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

section Cover

variable {V : Type*} [Finite V]

theorem exists_not_mem_of_sum_lt {ι : Type*} [Fintype ι] (S : ι → Set V)
    (h : ∑ i, (S i).ncard < Nat.card V) : ∃ v : V, ∀ i, v ∉ S i := by
  classical
  haveI := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  have hcov : (Set.univ : Set V) ⊆ ⋃ i, S i := by
    intro v _
    obtain ⟨i, hi⟩ := hcon v
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have h1 : (Set.univ : Set V).ncard ≤ (⋃ i, S i).ncard := Set.ncard_le_ncard hcov
  have h2 : (⋃ i, S i).ncard ≤ ∑ i, (S i).ncard := Set.ncard_iUnion_le_of_fintype S
  rw [Set.ncard_univ] at h1
  omega

end Cover

section Aff

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `S` lies in a translate of a subspace of dimension `≤ d`. -/
@[expose] def AffLE (S : Set V) (d : ℕ) : Prop :=
  ∃ (v₀ : V) (P : Submodule K V), Module.finrank K P ≤ d ∧ ∀ s ∈ S, s - v₀ ∈ P

theorem AffLE.mono {S : Set V} {d d' : ℕ} (h : AffLE (K := K) S d) (hd : d ≤ d') :
    AffLE (K := K) S d' := by
  obtain ⟨v, P, hP, hS⟩ := h
  exact ⟨v, P, hP.trans hd, hS⟩

theorem AffLE.subset {S S' : Set V} {d : ℕ} (h : AffLE (K := K) S d) (hS : S' ⊆ S) :
    AffLE (K := K) S' d := by
  obtain ⟨v, P, hP, hS'⟩ := h
  exact ⟨v, P, hP, fun s hs => hS' s (hS hs)⟩

theorem AffLE.ncard_le [Finite K] [Module.Finite K V] (hK : Nat.card K = 2) {S : Set V} {d : ℕ}
    (h : AffLE (K := K) S d) : S.ncard ≤ 2 ^ d := by
  obtain ⟨v, P, hP, hS⟩ := h
  haveI : Finite V := Module.finite_of_finite K
  have hsub : S ⊆ (fun p : V => v + p) '' (P : Set V) := by
    intro s hs
    exact ⟨s - v, hS s hs, by abel⟩
  calc S.ncard ≤ ((fun p : V => v + p) '' (P : Set V)).ncard := Set.ncard_le_ncard hsub
    _ ≤ (P : Set V).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card P := (Nat.card_coe_set_eq _).symm
    _ = 2 ^ Module.finrank K P := by
        rw [Module.natCard_eq_pow_finrank (K := K) (V := P), hK]
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hP

theorem affLE_submodule (P : Submodule K V) {d : ℕ} (h : Module.finrank K P ≤ d) :
    AffLE (K := K) (P : Set V) d := ⟨0, P, h, fun s hs => by simpa using hs⟩

theorem affLE_translate (P : Submodule K V) (v : V) {d : ℕ} (h : Module.finrank K P ≤ d) :
    AffLE (K := K) {w | w - v ∈ P} d := ⟨v, P, h, fun s hs => hs⟩

end Aff

theorem exists_pair_avoid {V : Type*} [AddCommGroup V] [Finite V] (Bad : Set V)
    (h : 2 * Bad.ncard < Nat.card V) :
    ∃ u₁ u₂ : V, u₁ ∉ Bad ∧ u₂ ∉ Bad ∧ u₁ + u₂ ∉ Bad := by
  have h1 : Bad.ncard < Nat.card V := by omega
  obtain ⟨u₁, hu₁⟩ := exists_not_mem_of_sum_lt (ι := Unit) (fun _ => Bad) (by simpa using h1)
  have hu₁' : u₁ ∉ Bad := hu₁ ()
  let S : Bool → Set V := fun b => if b then Bad else {v | u₁ + v ∈ Bad}
  have hS : ∑ b, (S b).ncard < Nat.card V := by
    have e : {v | u₁ + v ∈ Bad} = (fun b => -u₁ + b) '' Bad := by
      ext v
      constructor
      · intro hv; exact ⟨u₁ + v, hv, by abel⟩
      · rintro ⟨b, hb, rfl⟩; simpa using hb
    have : ({v | u₁ + v ∈ Bad} : Set V).ncard = Bad.ncard := by
      rw [e]; exact Set.ncard_image_of_injective _ (add_right_injective _)
    simp only [S, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    omega
  obtain ⟨u₂, hu₂⟩ := exists_not_mem_of_sum_lt S hS
  exact ⟨u₁, u₂, hu₁', hu₂ true, hu₂ false⟩

end CFSG.LeanEval.Ore.GLCore
