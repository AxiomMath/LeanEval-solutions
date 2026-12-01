module

public import LeanEval.Ore.Sporadic.LyR3.A11.Main

/-!
# Every element of `A₁₁` is conjugate to one of the 31 listed representatives
-/

public section

namespace CFSG.LeanEval.Ore.LyA11

open Equiv Perm

/-- The 31 representatives `repA j` meet every conjugacy class of `A₁₁`: they are pairwise
non-conjugate and the class sizes add up to `|A₁₁|`. -/
theorem cover_A11 (σ : alternatingGroup (Fin 11)) : ∃ j : Fin 31, IsConj (repA j) σ := by
  classical
  have : Fintype (alternatingGroup (Fin 11)) := Fintype.ofFinite _
  let cl : Fin 31 → Finset (alternatingGroup (Fin 11)) := fun j =>
    Finset.univ.filter fun y => IsConj (repA j) y
  have hcard : ∀ j, (cl j).card = (Nat.factorial 11 / 2) / cAj j := by
    intro j
    have h := class_card_repA j
    have hpos : cAj j ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact absurd h.symm (by norm_num [Nat.factorial])
    have e : (cl j).card = Nat.card {y : alternatingGroup (Fin 11) // IsConj (repA j) y} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [e]
    exact Nat.eq_div_of_mul_eq_left hpos h
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 31)), ∀ j ∈ (Finset.univ : Finset (Fin 31)), i ≠ j →
      Disjoint (cl i) (cl j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact repA_not_isConj hij (hy.trans hy'.symm)
  have hsum : (Finset.univ.biUnion cl).card = Fintype.card (alternatingGroup (Fin 11)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun j _ => hcard j), sum_class_sizes,
      ← Nat.card_eq_fintype_card, card_alt]
  have huniv : Finset.univ.biUnion cl = Finset.univ :=
    Finset.eq_univ_of_card _ hsum
  have hmem : σ ∈ Finset.univ.biUnion cl := by rw [huniv]; exact Finset.mem_univ _
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨j, -, hj⟩ := hmem
  simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj⟩

end CFSG.LeanEval.Ore.LyA11
