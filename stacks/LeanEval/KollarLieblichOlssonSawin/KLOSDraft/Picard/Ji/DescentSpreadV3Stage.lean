module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA1

set_option maxSynthPendingDepth 3

/-!
# Base change of a closed projective stage model along a field extension, with the comparison map

Variant of `exists_closedImmersion_model_baseChange` that also returns the projection
`h : X₀ ⟶ Xi` of the base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

theorem exists_stage_baseChange (n : ℕ) {S Xi X T T₀ : Scheme.{u}}
    (fi : Xi ⟶ S) (ji : Xi ⟶ projectiveSpaceOver n S) (hji : ji ≫ (projectiveSpaceOver n S ↘ S) = fi)
    (hfi : FinitePresentation fi) [IsClosedImmersion ji] (p : T₀ ⟶ S) (q : T ⟶ T₀)
    (f : X ⟶ T) (g : X ⟶ Xi) (j : X ⟶ projectiveSpaceOver n T)
    (hj : j ≫ (projectiveSpaceOver n T ↘ T) = f)
    (hpb : IsPullback g f fi (q ≫ p))
    (hgj : g ≫ ji = j ≫ projectiveSpaceOverMap n (q ≫ p)) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ T₀) (g₀ : X ⟶ X₀) (j₀ : X₀ ⟶ projectiveSpaceOver n T₀)
      (h : X₀ ⟶ Xi),
      FinitePresentation f₀ ∧ IsPullback g₀ f f₀ q ∧
      j₀ ≫ (projectiveSpaceOver n T₀ ↘ T₀) = f₀ ∧
      g₀ ≫ j₀ = j ≫ projectiveSpaceOverMap n q ∧ IsClosedImmersion j₀ ∧
      g₀ ≫ h = g ∧ f₀ ≫ p = h ≫ fi ∧ j₀ ≫ projectiveSpaceOverMap n p = h ≫ ji ∧
      IsPullback h f₀ fi p := by
  have hP := isPullback_projectiveSpaceOver_map n p
  have ht : IsPullback (pullback.snd p fi) (pullback.fst p fi) fi p :=
    (IsPullback.of_hasPullback p fi).flip
  have hw : (pullback.snd p fi ≫ ji) ≫ (projectiveSpaceOver n S ↘ S) =
      pullback.fst p fi ≫ p := by
    rw [Category.assoc, hji, ← pullback.condition]
  let j₀ := hP.lift _ _ hw
  have hj₁ : j₀ ≫ projectiveSpaceOverMap n p = pullback.snd p fi ≫ ji := hP.lift_fst _ _ hw
  have hj₂ : j₀ ≫ (projectiveSpaceOver n T₀ ↘ T₀) = pullback.fst p fi := hP.lift_snd _ _ hw
  have hw' : (f ≫ q) ≫ p = g ≫ fi := by rw [Category.assoc, ← hpb.w]
  let g₀ : X ⟶ pullback p fi := pullback.lift (f ≫ q) g hw'
  have hg₁ : g₀ ≫ pullback.fst p fi = f ≫ q := pullback.lift_fst _ _ _
  have hg₂ : g₀ ≫ pullback.snd p fi = g := pullback.lift_snd _ _ _
  refine ⟨_, pullback.fst p fi, g₀, j₀, pullback.snd p fi, FinitePresentation.of_isPullback ht hfi,
    ?_, hj₂, ?_, ?_, hg₂, pullback.condition, hj₁, ht⟩
  · have hs := hpb
    rw [← hg₂] at hs
    exact hs.of_right hg₁ ht
  · refine hP.hom_ext ?_ ?_
    · rw [Category.assoc, hj₁, ← Category.assoc, hg₂, hgj, Category.assoc,
        projectiveSpaceOverMap_comp]
    · have e : projectiveSpaceOverMap n q ≫ (projectiveSpaceOver n T₀ ↘ T₀) =
          (projectiveSpaceOver n T ↘ T) ≫ q := projectiveSpaceOverMap_fst n q
      rw [Category.assoc, hj₂, hg₁, Category.assoc, e, ← Category.assoc, hj]
  · have hsq : IsPullback (pullback.snd p fi) j₀ ji (projectiveSpaceOverMap n p) := by
      refine IsPullback.of_bot ?_ hj₁.symm hP
      rw [hj₂, hji]
      exact ht
    exact MorphismProperty.of_isPullback hsq inferInstance

end KLOS.Ji

end
