module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7Presentation

@[expose] public section

/-!
# Normalizing the order-three generator in finite coset actions

The low-index classifiers only need to enumerate involutions after the
order-three generator has been put into cycle normal form.  The lemmas here
isolate the uniform part of that reduction: every nontrivial cycle of a
permutation whose cube is one has length three.
-/

namespace Submission.Section7PermutationNormalization

noncomputable section

/-- The cycle type of a permutation whose cube is one consists entirely of
three-cycles. -/
theorem cycleType_eq_replicate_three_of_cube_eq_one
    {n : ℕ} (a : Equiv.Perm (Fin n)) (ha : a ^ 3 = 1) :
    a.cycleType = Multiset.replicate a.cycleType.card 3 := by
  rw [Multiset.eq_replicate_card]
  intro d hd
  have horder : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one ha
  have hdthree : d ∣ 3 :=
    (Equiv.Perm.dvd_of_mem_cycleType hd).trans horder
  rcases Nat.prime_three.eq_one_or_self_of_dvd d hdthree with hone | hthree
  · exact ((Equiv.Perm.one_lt_of_mem_cycleType hd).ne hone.symm).elim
  · exact hthree

/-- Consequently the number of nontrivial cycles is at most one third of
the degree. -/
theorem three_mul_cycleType_card_le
    {n : ℕ} (a : Equiv.Perm (Fin n)) (ha : a ^ 3 = 1) :
    3 * a.cycleType.card ≤ n := by
  have hsum := Equiv.Perm.sum_cycleType_le a
  rw [cycleType_eq_replicate_three_of_cube_eq_one a ha] at hsum
  simpa [Nat.mul_comm] using hsum

/-- A nonidentity order-three permutation has at least one three-cycle. -/
theorem cycleType_card_pos_of_ne_one
    {n : ℕ} {a : Equiv.Perm (Fin n)} (ha : a ≠ 1) :
    0 < a.cycleType.card :=
  Equiv.Perm.card_cycleType_pos.mpr ha

/-- Two permutations whose cubes are one and which have the same number of
nontrivial cycles are conjugate. -/
theorem exists_permCongr_eq_of_cube_eq_one_of_cycleType_card_eq
    {n : ℕ} (a x : Equiv.Perm (Fin n))
    (ha : a ^ 3 = 1) (hx : x ^ 3 = 1)
    (hcard : a.cycleType.card = x.cycleType.card) :
    ∃ e : Equiv.Perm (Fin n), e.permCongr a = x := by
  have hcycle : a.cycleType = x.cycleType := by
    rw [cycleType_eq_replicate_three_of_cube_eq_one a ha,
      cycleType_eq_replicate_three_of_cube_eq_one x hx, hcard]
  rcases isConj_iff.mp
      (Equiv.Perm.isConj_iff_cycleType_eq.mpr hcycle) with ⟨e, he⟩
  exact ⟨e, by simpa only [Equiv.permCongr_eq_mul] using he⟩

end

end Submission.Section7PermutationNormalization
