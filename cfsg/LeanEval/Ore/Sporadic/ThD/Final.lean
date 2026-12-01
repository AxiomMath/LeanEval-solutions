module

public import LeanEval.Ore.Sporadic.ThD.Cover
public import LeanEval.Ore.Sporadic.ThD.Comm
public import LeanEval.Ore.Sporadic.ThD.Comm39

/-!
# Th, Ore: the class data for `Th`, assembled from the per-class inputs
-/

public section

namespace CFSG.LeanEval.Ore.ThD

theorem reps_comm (i : Fin 48) : reps i ∈ commutatorSet ThG := by
  fin_cases i
  exacts [comm_odd_unique 0 (by decide) (by decide), comm_sq_real 1 5 (by decide) (by decide) (by decide), comm_odd_unique 2 (by decide) (by decide), comm_odd_unique 3 (by decide) (by decide), comm_odd_unique 4 (by decide) (by decide), comm_4a, comm_4b, comm_odd_unique 7 (by decide) (by decide), comm_6a, comm_6b, comm_6c, comm_odd_unique 11 (by decide) (by decide), comm_8a, comm_8b, comm_odd_unique 14 (by decide) (by decide), comm_odd_unique 15 (by decide) (by decide), comm_odd_unique 16 (by decide) (by decide), comm_sq_real 17 29 (by decide) (by decide) (by decide), comm_12a, comm_12b, comm_12c, comm_12d, comm_odd_unique 22 (by decide) (by decide), comm_sq_real 23 38 (by decide) (by decide) (by decide), comm_15a, comm_15b, comm_18a, comm_18b, comm_odd_unique 28 (by decide) (by decide), comm_20a, comm_odd_unique 30 (by decide) (by decide), comm_24a, comm_24b, comm_24c, comm_24d, comm_27a, comm_27b, comm_27c, comm_28a, comm_30a, comm_30b, comm_31 41 (Or.inl rfl), comm_31 42 (Or.inr rfl), comm_36a, comm_36b, comm_36c, comm_order39 _ (by simpa [ord] using reps_order 46), comm_order39 _ (by simpa [ord] using reps_order 47)]

/-- **Th class data** on `ThG = Carrier .Th`: 48 pairwise non-conjugate commutators `reps i` with
`|C(reps i)| ≤ cc i` and `|Th| ≤ Σ |Th| / cc i`. -/
theorem th_class_data_core :
    ∃ (n : ℕ) (r : Fin n → ThG) (c : Fin n → ℕ),
      (∀ i, r i ∈ commutatorSet ThG) ∧
      (∀ i, Nat.card (Subgroup.centralizer {r i}) ≤ c i) ∧
      (∀ i j, i ≠ j → ¬ IsConj (r i) (r j)) ∧
      Nat.card ThG ≤ ∑ i, Nat.card ThG / c i := by
  refine ⟨48, reps, cc, reps_comm, reps_card, nonconj_reps, ?_⟩
  rw [card_thG]
  exact class_sum

end CFSG.LeanEval.Ore.ThD
