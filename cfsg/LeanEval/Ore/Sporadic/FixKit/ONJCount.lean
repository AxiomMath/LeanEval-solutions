module

public import LeanEval.Ore.Sporadic.FixKit.ONJLines

public section

/-! # FixKit for `O'N`, `J`: lines versus vectors

`lines_vec`: if negation has no fixed vector, twice the number of lines fixed by `g` is the number of
vectors fixed by `g` plus the number sent to their negative.
-/

set_option maxRecDepth 100000

namespace FixKit.ONJ

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native Finset

open scoped Classical in
/-- fixed lines versus fixed vectors and anti-fixed vectors (`g v = -v`). -/
theorem lines_vec (g : J) (hnf : ∀ k : Fin nPts, negF k ≠ k) :
    2 * Nat.card {j : Fin nLines // g • j = j} =
      Nat.card {k : Fin nPts // g • k = k} + Nat.card {k : Fin nPts // g • k = negF k} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S1 := (univ : Finset (Fin nPts)).filter (fun k => g • k = k)
  set S2 := (univ : Finset (Fin nPts)).filter (fun k => g • k = negF k)
  set FL := (univ : Finset (Fin nLines)).filter (fun j => g • j = j)
  set S := (univ : Finset (Fin nPts)).filter (fun k => g • k = k ∨ g • k = negF k)
  have hS : S = S1 ∪ S2 := by ext k; simp [S, S1, S2]
  have hdis : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [S1, S2, mem_filter, mem_univ, true_and] at h1 h2
    exact hnf k (h2.symm.trans h1)
  have hA : S.card = S1.card + S2.card := by rw [hS, card_union_of_disjoint hdis]
  have hf : ∀ k ∈ S, lineF k ∈ FL := by
    intro k hk
    simp only [S, mem_filter, mem_univ, true_and] at hk
    simp only [FL, mem_filter, mem_univ, true_and]
    rw [← lineF_smul]
    rcases hk with h | h
    · rw [h]
    · rw [h, lineF_negF]
  have hfib : ∀ j ∈ FL, (S.filter (fun k => lineF k = j)).card = 2 := by
    intro j hj
    simp only [FL, mem_filter, mem_univ, true_and] at hj
    have hcase : g • repF j = repF j ∨ g • repF j = negF (repF j) := by
      apply (lineF_eq_iff (repF j) (g • repF j)).1
      rw [lineF_smul, lineF_repF, hj]
    have hmem : repF j ∈ S ∧ negF (repF j) ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      rcases hcase with h | h
      · exact ⟨Or.inl h, Or.inl (by rw [smul_negF, h])⟩
      · exact ⟨Or.inr h, Or.inr (by rw [smul_negF, h, negF_negF])⟩
    have heq : S.filter (fun k => lineF k = j) = {repF j, negF (repF j)} := by
      ext k
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, hk⟩
        have := (lineF_eq_iff (repF j) k).1 (by rw [lineF_repF, hk])
        exact this
      · rintro (rfl | rfl)
        · exact ⟨hmem.1, lineF_repF j⟩
        · exact ⟨hmem.2, by rw [lineF_negF, lineF_repF]⟩
    rw [heq, card_pair (hnf (repF j)).symm]
  have hB : S.card = 2 * FL.card := by
    rw [card_eq_sum_card_fiberwise hf, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  omega

end FixKit.ONJ
