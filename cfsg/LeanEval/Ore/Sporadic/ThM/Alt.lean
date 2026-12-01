module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Centralisers in `A9` from cycle types
-/

public section

namespace CFSG.LeanEval.Ore.ThM

open Equiv

instance instDecDisj9 : DecidableRel (Perm.Disjoint : Perm (Fin 9) → Perm (Fin 9) → Prop) :=
  fun f g => inferInstanceAs (Decidable (∀ x, f x = x ∨ g x = x))

theorem cycleType_formPerm_prod (ls : List (List (Fin 9)))
    (hnd : ∀ l ∈ ls, l.Nodup ∧ 2 ≤ l.length)
    (hd : (ls.map List.formPerm).Pairwise Perm.Disjoint) :
    (ls.map List.formPerm).prod.cycleType = ↑(ls.map List.length) := by
  rw [Perm.cycleType_eq (ls.map List.formPerm) rfl ?_ hd]
  · congr 1
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    obtain ⟨h1, h2⟩ := hnd l hl
    simp only [Function.comp]
    rw [List.support_formPerm_of_nodup l h1 (fun x hx => by simp [hx] at h2)]
    exact List.toFinset_card_of_nodup h1
  · intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    obtain ⟨h1, h2⟩ := hnd l hl
    exact List.isCycle_formPerm h1 h2

/-- the centraliser in `Perm (Fin 9)` of a product of disjoint cycles -/
theorem card_cent_perm9 (ls : List (List (Fin 9))) (c : ℕ)
    (hnd : ∀ l ∈ ls, l.Nodup ∧ 2 ≤ l.length)
    (hd : (ls.map List.formPerm).Pairwise Perm.Disjoint)
    (hc : Nat.factorial (Fintype.card (Fin 9) - (ls.map List.length).sum) * (ls.map List.length).prod *
      ∏ n ∈ (ls.map List.length).toFinset, Nat.factorial ((ls.map List.length).count n) = c) :
    Nat.card (Subgroup.centralizer {(ls.map List.formPerm).prod}) = c := by
  rw [Perm.nat_card_centralizer, cycleType_formPerm_prod ls hnd hd]
  simpa using hc

/-- the centraliser in `A9` is at most the centraliser in `S9` -/
theorem card_alt_cent_le (σ : Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9)) :
    Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤
      Nat.card (Subgroup.centralizer {σ}) := by
  refine Nat.card_le_card_of_injective (fun t => ⟨t.1.1, ?_⟩) ?_
  · have := Subgroup.mem_centralizer_singleton_iff.1 t.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg Subtype.val this
  · intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun u => u.1) h))

/-- if the centraliser contains an odd permutation, `A9` has half of it -/
theorem card_alt_cent_half (σ : Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9))
    (τ : Perm (Fin 9)) (hτ : Perm.sign τ = -1) (hcomm : τ * σ = σ * τ) :
    2 * Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤
      Nat.card (Subgroup.centralizer {σ}) := by
  have hτc : τ ∈ Subgroup.centralizer ({σ} : Set (Perm (Fin 9))) := by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact hcomm
  let F : Bool × Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))} →
      Subgroup.centralizer ({σ} : Set (Perm (Fin 9))) := fun p =>
    if p.1 then ⟨τ * p.2.1.1, Subgroup.mul_mem _ hτc (by
        have := Subgroup.mem_centralizer_singleton_iff.1 p.2.2
        rw [Subgroup.mem_centralizer_singleton_iff]; exact congrArg Subtype.val this)⟩
    else ⟨p.2.1.1, by
        have := Subgroup.mem_centralizer_singleton_iff.1 p.2.2
        rw [Subgroup.mem_centralizer_singleton_iff]; exact congrArg Subtype.val this⟩
  have hinj : Function.Injective F := by
    rintro ⟨b1, c1⟩ ⟨b2, c2⟩ h
    have sg : ∀ c : Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))},
        Perm.sign c.1.1 = 1 := fun c => Perm.mem_alternatingGroup.1 c.1.2
    cases b1 <;> cases b2
    · simp only [F, Bool.false_eq_true, if_false] at h
      have := congrArg Subtype.val h
      exact Prod.ext rfl (Subtype.ext (Subtype.ext this))
    · simp only [F, Bool.false_eq_true, if_false, if_true] at h
      have h' := congrArg (fun u => Perm.sign u.1) h
      simp [Perm.sign_mul, hτ, sg] at h'
    · simp only [F, Bool.false_eq_true, if_false, if_true] at h
      have h' := congrArg (fun u => Perm.sign u.1) h
      simp [Perm.sign_mul, hτ, sg] at h'
    · simp only [F, if_true] at h
      have := mul_left_cancel (congrArg Subtype.val h)
      exact Prod.ext rfl (Subtype.ext (Subtype.ext this))
  have := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  exact this

end CFSG.LeanEval.Ore.ThM
