module

public import LeanEval.Ore.Lie.GLCore.Split2Hyper

/-!
# split_two, regime A, `N = 6`: counting lemmas (pair selection, cosets)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

theorem ncard_submodule [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (S : Submodule K V) : (S : Set V).ncard = 2 ^ finrank K S := by
  haveI : Finite V := Module.finite_of_finite K
  rw [← Nat.card_coe_set_eq]
  show Nat.card ↥S = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥S), hK]

theorem exists_not_mem_of_ncard_lt {V : Type*} [Finite V] (S : Set V) (h : S.ncard < Nat.card V) :
    ∃ v, v ∉ S := by
  by_contra hcon
  push Not at hcon
  have : S = Set.univ := Set.eq_univ_of_forall hcon
  rw [this, Set.ncard_univ] at h
  omega

/-- Second vector of the pair, once the first is fixed. -/
theorem pair_generic [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    [Finite V] (G : Submodule K V) (F : Set V) (hGF : (G : Set V) ⊆ F) (u₁ : V)
    (h : 2 * Nat.card ↥G + 2 * (F \ ((G : Set V) ∪ (fun x => u₁ + x) '' (G : Set V))).ncard
      < Nat.card V) :
    ∃ u₂, u₂ ∉ F ∧ u₁ + u₂ ∉ F := by
  classical
  have h2K := card_two_char hK
  set B : Set V := F \ ((G : Set V) ∪ (fun x => u₁ + x) '' (G : Set V)) with hB
  let Bad : Set V := (G : Set V) ∪ (fun x => u₁ + x) '' (G : Set V) ∪ B ∪ (fun x => u₁ + x) '' B
  have hGc : (G : Set V).ncard = Nat.card ↥G := (Nat.card_coe_set_eq _).symm
  have hcard : Bad.ncard < Nat.card V := by
    have e1 : ((fun x => u₁ + x) '' (G : Set V)).ncard ≤ (G : Set V).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    have e2 : ((fun x => u₁ + x) '' B).ncard ≤ B.ncard := Set.ncard_image_le (Set.toFinite _)
    have u1 := Set.ncard_union_le ((G : Set V) ∪ (fun x => u₁ + x) '' (G : Set V) ∪ B)
      ((fun x => u₁ + x) '' B)
    have u2 := Set.ncard_union_le ((G : Set V) ∪ (fun x => u₁ + x) '' (G : Set V)) B
    have u3 := Set.ncard_union_le (G : Set V) ((fun x => u₁ + x) '' (G : Set V))
    simp only [Bad]
    omega
  obtain ⟨u₂, hu₂⟩ := exists_not_mem_of_ncard_lt Bad hcard
  have hu₂G : u₂ ∉ (G : Set V) := fun hh => hu₂ (Or.inl (Or.inl (Or.inl hh)))
  have hu₂G' : u₂ ∉ (fun x => u₁ + x) '' (G : Set V) := fun hh => hu₂ (Or.inl (Or.inl (Or.inr hh)))
  have hu₂B : u₂ ∉ B := fun hh => hu₂ (Or.inl (Or.inr hh))
  have hu₂B' : u₂ ∉ (fun x => u₁ + x) '' B := fun hh => hu₂ (Or.inr hh)
  have hdbl : ∀ v : V, v + v = 0 := fun v => by rw [← two_smul K v, h2K, zero_smul]
  have hcancel : u₁ + (u₁ + u₂) = u₂ := by rw [← add_assoc, hdbl, zero_add]
  refine ⟨u₂, fun hF => hu₂B ⟨hF, ?_⟩, fun hF => ?_⟩
  · rintro (hh | hh)
    · exact hu₂G hh
    · exact hu₂G' hh
  · apply hu₂B'
    refine ⟨u₁ + u₂, ⟨hF, ?_⟩, hcancel⟩
    rintro (hh | ⟨g, hg, hgg⟩)
    · apply hu₂G'
      exact ⟨u₁ + u₂, hh, hcancel⟩
    · apply hu₂G
      have h3 : u₁ + g = u₁ + u₂ := hgg
      have : g = u₂ := add_left_cancel h3
      rw [← this]; exact hg

end CFSG.LeanEval.Ore.GLCore
