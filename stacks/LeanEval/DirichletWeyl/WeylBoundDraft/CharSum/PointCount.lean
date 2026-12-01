module

public import Mathlib.FieldTheory.Finite.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Point count of the arrangement complement `X'` (BLUEPRINT-CS.md, N0.5)

`X' = {(r,w) : r (r-1) w (w-1) (rw-1) ≠ 0}` has `(q-2)(q-3)` points over `𝔽_q`. (Its value 2 at `q =
1` matches the Euler characteristic `h²_c = 2` used in node PE.)
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `#X'(K) = (q-2)(q-3)` (as integers, valid for every finite field). Count: for `r ∉ {0,1}`, `w`
avoids the three
distinct values `0, 1, 1/r`; so `(q-2)(q-3)`. -/
theorem card_arrangement_complement :
    ((Finset.univ.filter (fun x : K × K =>
        x.1 * (x.1 - 1) * x.2 * (x.2 - 1) * (x.1 * x.2 - 1) ≠ 0)).card : ℤ) =
      ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) := by
  have hfib : ∀ r : K, (Finset.univ.filter (fun w : K =>
      r * (r - 1) * w * (w - 1) * (r * w - 1) ≠ 0)).card =
      if r = 0 ∨ r = 1 then 0 else Fintype.card K - 3 := by
    intro r
    split_ifs with h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      rcases h with rfl | rfl <;> simp
    · push Not at h
      obtain ⟨h0, h1⟩ := h
      have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr h1
      have : (Finset.univ.filter (fun w : K =>
          r * (r - 1) * w * (w - 1) * (r * w - 1) ≠ 0)) = Finset.univ \ {0, 1, r⁻¹} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq, mul_eq_zero, sub_eq_zero]
        constructor
        · intro h
          push Not at h
          obtain ⟨⟨⟨⟨_, _⟩, hw0⟩, hw1⟩, hrw⟩ := h
          refine ⟨hw0, hw1, ?_⟩
          rintro rfl
          exact hrw (mul_inv_cancel₀ h0)
        · rintro ⟨hw0, hw1, hw2⟩
          push Not
          refine ⟨⟨⟨⟨h0, h1⟩, hw0⟩, hw1⟩, fun hrw => hw2 ?_⟩
          exact (eq_inv_of_mul_eq_one_right hrw)
      rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      congr 1
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals first
        | simp [h0.symm, zero_ne_one, h0, h1, inv_eq_one]
        | simp [h0, h1, inv_eq_one, eq_comm]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hA : (Finset.univ.filter (fun r : K => ¬(r = 0 ∨ r = 1))).card = Fintype.card K - 2 := by
    have : (Finset.univ.filter (fun r : K => ¬(r = 0 ∨ r = 1))) = Finset.univ \ {0, 1} := by
      ext r; simp
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair zero_ne_one]
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hsum : (∑ x : K, ∑ y : K, if (x, y).1 * ((x, y).1 - 1) * (x, y).2 * ((x, y).2 - 1) *
      ((x, y).1 * (x, y).2 - 1) ≠ 0 then 1 else 0) =
      (Fintype.card K - 2) * (Fintype.card K - 3) := by
    simp only [← Finset.card_filter]
    simp only [hfib]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hA, smul_eq_mul]
  rw [hsum]
  have h3 : 3 ≤ Fintype.card K ∨ Fintype.card K = 2 := by omega
  rcases h3 with h3 | h3
  · push_cast [Nat.cast_sub h2, Nat.cast_sub h3]; ring
  · simp [h3]

end DirichletWeylBound.CharSum
