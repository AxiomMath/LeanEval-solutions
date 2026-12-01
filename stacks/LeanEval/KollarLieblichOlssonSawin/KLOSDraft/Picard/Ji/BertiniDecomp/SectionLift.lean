module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier

set_option maxSynthPendingDepth 3

/-!
# Morphisms from reduced schemes factoring through a section of a separated morphism
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Ji.GFD3

/-- If `j` is a section of a separated morphism `s : B ⟶ P`, and `a : T ⟶ B` is a morphism from a
reduced scheme with image inside the range of `j`, then `a = (a ≫ s) ≫ j`. -/
theorem eq_comp_section_of_reduced {T B P : Scheme.{u}} [IsReduced T] (s : B ⟶ P) [IsSeparated s]
    (j : P ⟶ B) (hj : j ≫ s = 𝟙 P) (a : T ⟶ B) (ha : ∀ t, a t ∈ Set.range j) :
    a = (a ≫ s) ≫ j := by
  haveI : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ s) := by rw [hj]; infer_instance
    exact IsClosedImmersion.of_comp j s
  haveI : Surjective (pullback.fst a j) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    ext t; simpa using ha t
  haveI : IsIso (pullback.fst a j) := isIso_of_isClosedImmersion_of_surjective _
  have h1 : a = (inv (pullback.fst a j) ≫ pullback.snd a j) ≫ j := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have h2 : a ≫ s = inv (pullback.fst a j) ≫ pullback.snd a j := by
    conv_lhs => rw [h1]
    simp [hj]
  rw [h2]; exact h1

end KLOS.Ji.GFD3
