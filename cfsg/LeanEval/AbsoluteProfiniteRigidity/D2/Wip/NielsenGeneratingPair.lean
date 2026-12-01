module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenCancellationTie
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenWordLength

@[expose] public section

/-! A minimal generating pair has length two, proving the rank-two Nielsen
basis theorem from explicit cancellation inequalities. -/

namespace Submission.NielsenGeneratingPair

open FreeGroup
open Submission.NielsenPairMoves
open Submission.NielsenMinimalPair
open Submission.NielsenSignedPair
open Submission.NielsenCancellationTie
open Submission.FreeGroupCancellationLength
open scoped commutatorElement

noncomputable section

def evaluate (p : F × F) : F →* F := FreeGroup.lift (entry p)

theorem evaluate_word (p : F × F) (g : F) :
    (g.toWord.map (value p)).prod = evaluate p g := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := g)]
  rw [evaluate, FreeGroup.lift_mk]
  congr 2
  funext a
  rcases a with ⟨i, s⟩
  cases s <;> rfl

theorem evaluate_surjective (p : F × F) (hgen : generatedPair p = ⊤) :
    Function.Surjective (evaluate p) := by
  apply MonoidHom.range_eq_top.mp
  have hrange : Set.range (entry p) = ({p.1, p.2} : Set F) := by
    ext z
    simp [Set.mem_range, Fin.exists_fin_two, entry, eq_comm]
  rw [evaluate, FreeGroup.range_lift_eq_closure, hrange]
  exact hgen

/-- The substitution associated to a minimal noncommuting generating pair
cannot shorten any reduced word. -/
theorem length_le_evaluate {p : F × F} (hmin : IsMinimal p)
    (hgen : generatedPair p = ⊤) (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) (g : F) :
    length g ≤ length (evaluate p g) := by
  have h := Submission.NielsenWordLength.length_product_ge (value p)
    (value_ne_one hnoncomm)
    (Submission.NielsenSignedPair.twice_cancellation_le hmin hnoncomm)
    (triple_strict hmin hgen hnoncomm) g.toWord g.isReduced_toWord
  rw [evaluate_word] at h
  exact h

/-- Each standard generator is the image of one signed letter. -/
theorem generator_is_signed_value {p : F × F} (hmin : IsMinimal p)
    (hgen : generatedPair p = ⊤) (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) (i : Fin 2) :
    ∃ a : Letter, value p a = FreeGroup.of i := by
  obtain ⟨g, hg⟩ := evaluate_surjective p hgen (FreeGroup.of i)
  have hl := length_le_evaluate hmin hgen hnoncomm g
  rw [hg] at hl
  have hli : length (FreeGroup.of i) = 1 := by simp [length]
  have hg0 : g ≠ 1 := by
    intro hg0
    rw [hg0, (evaluate p).map_one] at hg
    exact FreeGroup.of_ne_one i hg.symm
  have hpos : 0 < length g := Nat.pos_of_ne_zero (fun h => hg0 ((length_eq_zero_iff g).mp h))
  have hl1 : g.toWord.length = 1 := by change length g = 1; omega
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl1
  refine ⟨a, ?_⟩
  have he := evaluate_word p g
  rw [ha, hg] at he
  simpa using he

/-- Equal generator indices can differ only by inversion. -/
theorem value_eq_or_inv_of_index_eq (p : F × F) (a b : Letter) (hi : a.1 = b.1) :
    value p a = value p b ∨ value p a = (value p b)⁻¹ := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  change i = j at hi
  subst j
  cases s <;> cases t <;> simp [value]

/-- Minimal noncommuting generating pairs have exactly total length two. -/
theorem minimal_weight_eq_two {p : F × F} (hmin : IsMinimal p)
    (hgen : generatedPair p = ⊤) (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) : weight p = 2 := by
  obtain ⟨a, ha⟩ := generator_is_signed_value hmin hgen hnoncomm 0
  obtain ⟨b, hb⟩ := generator_is_signed_value hmin hgen hnoncomm 1
  have hi : a.1 ≠ b.1 := by
    intro hi
    rcases value_eq_or_inv_of_index_eq p a b hi with he | he
    · rw [ha, hb] at he
      exact Fin.zero_ne_one (FreeGroup.of_injective he)
    · rw [ha, hb] at he
      have hh := congrArg FreeGroup.toWord he
      simp [FreeGroup.toWord_inv, FreeGroup.invRev] at hh
  rw [signed_pair_weight p a b hi]
  simp [weight, ha, hb, length]

/-- Every noncommuting generating pair is obtained from the standard free
basis by elementary Nielsen transformations. -/
theorem standard_pair_nielsen_of_generates (p : F × F)
    (hgen : generatedPair p = ⊤) (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) :
    NielsenEquivalent (Submission.NielsenShortPair.generatorA,
      Submission.NielsenShortPair.generatorB) p := by
  obtain ⟨q, hpq, hmin, hqgen, hqnoncomm⟩ := exists_minimal_generating p hgen hnoncomm
  have hw := minimal_weight_eq_two hmin hqgen hqnoncomm
  have hshort := Submission.NielsenShortPair.short_pair_nielsen q.1 q.2
    (show FreeGroup.norm q.1 + FreeGroup.norm q.2 ≤ 2 from Nat.le_of_eq hw) hqnoncomm
  exact hshort.trans hpq.symm

end

end Submission.NielsenGeneratingPair
