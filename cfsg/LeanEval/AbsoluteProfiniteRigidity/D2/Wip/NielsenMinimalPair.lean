module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenInnerConjugation
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenShortPair
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeGroupCancellationLength

@[expose] public section

/-! Minimal representatives of elementary Nielsen classes and pair shortening. -/

namespace Submission.NielsenMinimalPair

open Submission.NielsenPairMoves
open Submission.FreeGroupCancellationLength
open scoped commutatorElement

noncomputable section

abbrev F := FreeGroup (Fin 2)

def weight (p : F × F) : ℕ := length p.1 + length p.2

def IsMinimal (p : F × F) : Prop :=
  ∀ q, NielsenEquivalent p q → weight p ≤ weight q

/-- Every pair has a minimum-total-length representative in its elementary
Nielsen class. No completeness theorem is used. -/
theorem exists_minimal (p : F × F) :
    ∃ q, NielsenEquivalent p q ∧ IsMinimal q := by
  classical
  let P : ℕ → Prop := fun n => ∃ q, NielsenEquivalent p q ∧ weight q = n
  have hex : ∃ n, P n := ⟨weight p, p, NielsenEquivalent.refl p, rfl⟩
  obtain ⟨q, hpq, hq⟩ := Nat.find_spec hex
  refine ⟨q, hpq, ?_⟩
  intro r hqr
  have hr : P (weight r) := ⟨r, hpq.trans hqr, rfl⟩
  have hn := Nat.find_min' hex hr
  omega

/-- A length-preserving elementary change retains minimality. -/
theorem IsMinimal.of_nielsen {p q : F × F} (hp : IsMinimal p)
    (hpq : NielsenEquivalent p q) (hw : weight p = weight q) : IsMinimal q := by
  intro r hqr
  rw [← hw]
  exact hp r (hpq.trans hqr)

/-- In a minimal pair, multiplying its first entry by the second cannot
shorten the first entry. -/
theorem IsMinimal.length_left_le_mul {x y : F} (hp : IsMinimal (x, y)) :
    length x ≤ length (x * y) := by
  have h := hp _ (NielsenEquivalent.shear x y 1)
  simpa only [weight, zpow_one, Nat.add_le_add_iff_right] using h

/-- The analogous inequality obtained by changing the second entry. -/
theorem IsMinimal.length_right_le_mul {x y : F} (hp : IsMinimal (x, y)) :
    length y ≤ length (x * y) := by
  have h := hp _ ((NielsenEquivalent.swap x y).trans
    (NielsenEquivalent.left_shear y x 1))
  simp only [weight, zpow_one] at h
  omega

/-- Cancellation between different entries of a minimal pair consumes at
most half of either entry. -/
theorem IsMinimal.twice_cancellation_le {x y : F} (hp : IsMinimal (x, y)) :
    2 * cancellation x y ≤ length x ∧ 2 * cancellation x y ≤ length y := by
  have hx := hp.length_left_le_mul
  have hy := hp.length_right_le_mul
  have he := twice_cancellation x y
  omega

/-- Noncommutativity is preserved by a Nielsen sequence. -/
theorem noncommutator_of_nielsen {p q : F × F} (h : NielsenEquivalent p q)
    (hp : ⁅p.1, p.2⁆ ≠ 1) : ⁅q.1, q.2⁆ ≠ 1 := by
  intro hq
  rcases h.commutator with hc | hc
  · rw [hq] at hc
    exact hp (isConj_one_left.mp hc)
  · rw [hq, inv_one] at hc
    exact hp (isConj_one_left.mp hc)

/-- All three properties needed by the reduction argument are retained. -/
theorem exists_minimal_generating (p : F × F) (hgen : generatedPair p = ⊤)
    (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) :
    ∃ q, NielsenEquivalent p q ∧ IsMinimal q ∧ generatedPair q = ⊤ ∧
      ⁅q.1, q.2⁆ ≠ 1 := by
  obtain ⟨q, hpq, hmin⟩ := exists_minimal p
  exact ⟨q, hpq, hmin, hpq.generatedPair_eq.symm.trans hgen,
    noncommutator_of_nielsen hpq hnoncomm⟩

end

end Submission.NielsenMinimalPair
