module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteCoordinateSplit
open MeasureTheory

/-- The measure-theoretic split at a distinguished coordinate for any finite index set. -/
def splitAt {α : Type*} [DecidableEq α] (j : α) :
    (α → ℝ) ≃ᵐ (ℝ × ({i : α // i ≠ j} → ℝ)) where
  toEquiv := Equiv.piSplitAt j (fun _ => ℝ)
  measurable_toFun := (measurable_pi_apply j).prodMk (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i=j
    · subst i
      simpa [Equiv.piSplitAt] using measurable_fst
    · simpa [Equiv.piSplitAt,hi,Function.comp_def] using (measurable_pi_apply (⟨i,hi⟩ : {i : α // i ≠ j})).comp measurable_snd

theorem measurePreserving_splitAt {α : Type*} [Fintype α] [DecidableEq α] (j : α) :
    MeasurePreserving (splitAt j) := by
  let : Unique {i : α // i=j} := ⟨⟨j,rfl⟩,by rintro ⟨i,rfl⟩; rfl⟩
  have h := (volume_preserving_funUnique {i : α // i=j} ℝ).prod
    (MeasurePreserving.id (volume : Measure ({i : α // i≠j} → ℝ)))
  simp_rw [← Measure.volume_eq_prod] at h
  have hp : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) (fun i => i=j))
      volume (volume : Measure (({i : α // i=j} → ℝ) × ({i : α // i≠j} → ℝ))) := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : α => ℝ) (fun i => i=j)
    all_goals first | rfl | exact Subsingleton.elim _ _
  exact h.comp hp

end DirichletWeylBound.FiniteCoordinateSplit
