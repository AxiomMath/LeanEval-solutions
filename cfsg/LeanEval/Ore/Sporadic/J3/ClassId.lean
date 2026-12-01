module

public import LeanEval.Ore.Sporadic.ClassPartition

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- Class partition with the identity treated separately. -/
theorem commutatorSet_of_classes_nonid [Finite G] {ι : Type*} [Fintype ι] (r : ι → G)
    (c : ι → ℕ) (hr : ∀ i, r i ∈ commutatorSet G) (hne1 : ∀ i, r i ≠ 1)
    (hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j))
    (hc : ∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i)
    (hsum : Nat.card G ≤ 1 + ∑ i, Nat.card G / c i) :
    commutatorSet G = Set.univ := by
  classical
  refine commutatorSet_eq_univ_of_classes (ι := Option ι) (fun o => o.elim 1 r)
    (fun o => o.elim (Nat.card G) c) ?_ ?_ ?_ ?_
  · intro o
    cases o with
    | none => exact ⟨1, 1, by simp⟩
    | some i => exact hr i
  · intro o o' hoo
    cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hoo
      | some j =>
        intro h
        exact hne1 j (isConj_one_right.1 h)
    | some i =>
      cases o' with
      | none =>
        intro h
        exact hne1 i (isConj_one_left.1 h)
      | some j =>
        exact hne i j (fun h => hoo (by rw [h]))
  · intro o
    cases o with
    | none =>
      show Nat.card (Subgroup.centralizer ({(1 : G)} : Set G)) ≤ Nat.card G
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    | some i => exact hc i
  · rw [Fintype.sum_option]
    simpa [Nat.div_self Nat.card_pos, add_comm] using hsum

end CFSG.LeanEval.Ore
