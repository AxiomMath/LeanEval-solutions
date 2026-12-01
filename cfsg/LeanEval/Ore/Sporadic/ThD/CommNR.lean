module

public import LeanEval.Ore.Sporadic.ThD.CommLem

/-!
# Th, Ore: non-reality of the inverse pairs of classes

`NonReal i` : `reps i` is not conjugate to its inverse.  For a pair of classes `(a, b)` of the same order whose
second member is the inverse of the first (`12a/12b`, `27b/27c`) it follows from `nc_a_b`; for `15a/15b`
and `30a/30b` (where `reps b ~ (reps a)^11`) it follows from `nc_a_b` and `nonreal_15`, `nonreal_30`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

/-- `reps i` is not conjugate to its inverse -/
@[expose] def NonReal (i : Fin 48) : Prop := ¬ IsConj (reps i) (reps i)⁻¹

theorem nonreal_pair_inv {a b : Fin 48} (hinv : IsConj (reps b) (reps a)⁻¹)
    (hnc : ¬ IsConj (reps a) (reps b)) : NonReal a ∧ NonReal b := by
  refine ⟨fun h => hnc (h.trans hinv.symm), fun h => hnc ?_⟩
  have h2 : IsConj (reps b)⁻¹ (reps a) := by simpa using isConj_inv hinv
  exact (h.trans h2).symm

theorem nonreal_pair_15 (h : IsConj (reps 25) (reps 24 ^ 11)) (hnc : ¬ IsConj (reps 24) (reps 25)) :
    NonReal 24 ∧ NonReal 25 := by
  have all15 : ∀ k : Fin 48, ord k = 15 → k = 24 ∨ k = 25 := by decide
  have o24 : orderOf (reps 24) = 15 := by rw [reps_order]; rfl
  have o25 : orderOf (reps 25) = 15 := by rw [reps_order]; rfl
  have e121 : ((reps 24) ^ 11) ^ 11 = reps 24 := by
    rw [← pow_mul, show 11 * 11 = 15 * 8 + 1 by norm_num, pow_succ, pow_mul, ← o24, pow_orderOf_eq_one,
      one_pow, one_mul]
  have h25 : IsConj ((reps 25) ^ 11) (reps 24) := by
    have := isConj_pow h 11
    rwa [e121] at this
  have cls : ∀ y : ThG, orderOf y = 15 → IsConj y (reps 24) ∨ IsConj y (reps 25) := by
    intro y hy
    obtain ⟨k, hk⟩ := reps_cover y
    have : ord k = 15 := by rw [← reps_order k, ← hy]; exact (orderOf_eq_of_isConj hk).symm
    rcases all15 k this with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  refine ⟨nonreal_15 o24 (fun y hy => ?_) (fun h' => hnc (h'.trans h.symm)), nonreal_15 o25 (fun y hy => ?_)
    (fun h' => hnc (h'.trans h25).symm)⟩
  · rcases cls y hy with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1.trans h)
  · rcases cls y hy with h1 | h1
    · exact Or.inr (h1.trans h25.symm)
    · exact Or.inl h1

theorem nonreal_pair_30 (h : IsConj (reps 40) (reps 39 ^ 11)) (hnc : ¬ IsConj (reps 39) (reps 40)) :
    NonReal 39 ∧ NonReal 40 := by
  have all30 : ∀ k : Fin 48, ord k = 30 → k = 39 ∨ k = 40 := by decide
  have o39 : orderOf (reps 39) = 30 := by rw [reps_order]; rfl
  have o40 : orderOf (reps 40) = 30 := by rw [reps_order]; rfl
  have e121 : ((reps 39) ^ 11) ^ 11 = reps 39 := by
    rw [← pow_mul, show 11 * 11 = 30 * 4 + 1 by norm_num, pow_succ, pow_mul, ← o39, pow_orderOf_eq_one,
      one_pow, one_mul]
  have h40 : IsConj ((reps 40) ^ 11) (reps 39) := by
    have := isConj_pow h 11
    rwa [e121] at this
  have cls : ∀ y : ThG, orderOf y = 30 → IsConj y (reps 39) ∨ IsConj y (reps 40) := by
    intro y hy
    obtain ⟨k, hk⟩ := reps_cover y
    have : ord k = 30 := by rw [← reps_order k, ← hy]; exact (orderOf_eq_of_isConj hk).symm
    rcases all30 k this with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  refine ⟨nonreal_30 o39 (fun y hy => ?_) (fun h' => hnc (h'.trans h.symm)), nonreal_30 o40 (fun y hy => ?_)
    (fun h' => hnc (h'.trans h40).symm)⟩
  · rcases cls y hy with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1.trans h)
  · rcases cls y hy with h1 | h1
    · exact Or.inr (h1.trans h40.symm)
    · exact Or.inl h1

end CFSG.LeanEval.Ore.ThD
