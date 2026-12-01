module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinGeneral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

set_option maxSynthPendingDepth 3

/-!
# Connectedness of the fibres of a smooth proper family over an open of the affine line
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron

universe u

namespace KLOS.Lsim

variable {k : Type u} [Field k] {X₀ : Scheme.{u}}

instance isIntegral_line : IsIntegral (Line k) := by
  have : IsIntegral (Spec (.of (MvPolynomial PUnit.{u+1} k))) := inferInstance
  exact isIntegral_of_isOpenImmersion (AffineSpace.SpecIso PUnit.{u+1} (.of k)).hom

instance isNormal_line : IsNormal (Line k) := by
  have : IsNormal (Spec (.of (MvPolynomial PUnit.{u+1} k))) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  exact isNormal_of_isOpenImmersion (AffineSpace.SpecIso PUnit.{u+1} (.of k)).hom

theorem smooth_restrict_of_smoothOver (f₀ : X₀ ⟶ Line k) (Ω₀ : (Line k).Opens)
    (hsm : SmoothOver 1 f₀ Ω₀) : Smooth (f₀ ∣_ Ω₀) := by
  have h1 : Smooth ((f₀ ⁻¹ᵁ Ω₀).ι ≫ f₀) := 
    haveI : SmoothOfRelativeDimension 1 ((f₀ ⁻¹ᵁ Ω₀).ι ≫ f₀) := hsm
    SmoothOfRelativeDimension.smooth 1 _
  rw [← morphismRestrict_ι] at h1
  have hP : IsPullback (𝟙 _) (f₀ ∣_ Ω₀) ((f₀ ∣_ Ω₀) ≫ Ω₀.ι) Ω₀.ι :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback hP h1

theorem connOver_of_generic_aux (f₀ : X₀ ⟶ Line k) (hf₀ : IsProjectiveMorphism f₀)
    (Ω₀ : (Line k).Opens) (hΩ₀ : (Ω₀ : Set (Line k)).Nonempty) (hsm : SmoothOver 1 f₀ Ω₀)
    (hgen : ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line k),
      (∀ x, y.base x = genericPoint (Line k)) →
        ConnectedSpace (pullback f₀ y : Scheme.{u})) :
    ConnOver f₀ Ω₀ := by
  haveI := isProper_of_isProjectiveMorphism f₀ hf₀
  haveI : Nonempty Ω₀ := hΩ₀.to_subtype
  haveI : IsIntegral Ω₀.toScheme := isIntegral_of_isOpenImmersion Ω₀.ι
  haveI : IsNormal Ω₀.toScheme := isNormal_of_isOpenImmersion Ω₀.ι
  haveI : Smooth (f₀ ∣_ Ω₀) := smooth_restrict_of_smoothOver f₀ Ω₀ hsm
  have hpb := isPullback_morphismRestrict f₀ Ω₀
  have hGC : GeometricallyConnected (f₀ ∣_ Ω₀) := by
    apply geometricallyConnected_of_smooth_of_proper
    rw [GeometricallyConnected.eq_geometrically,
      geometrically_iff_of_isClosedUnderIsomorphisms]
    intro K _ y
    set q := Ω₀.toScheme.fromSpecResidueField (genericPoint Ω₀.toScheme) with hq
    have s1 : IsPullback (pullback.fst ((f₀ ∣_ Ω₀).fiberToSpecResidueField
        (genericPoint Ω₀.toScheme)) y) (pullback.snd ((f₀ ∣_ Ω₀).fiberToSpecResidueField
        (genericPoint Ω₀.toScheme)) y) _ y := .of_hasPullback _ _
    have s2 : IsPullback (pullback.fst (f₀ ∣_ Ω₀) q) ((f₀ ∣_ Ω₀).fiberToSpecResidueField
        (genericPoint Ω₀.toScheme)) (f₀ ∣_ Ω₀) q := .of_hasPullback _ _
    have s3 := (s1.paste_horiz s2).paste_horiz hpb.flip
    have hy : ∀ x, (((y ≫ q) ≫ Ω₀.ι : Spec (.of K) ⟶ Line k)).base x =
        genericPoint (Line k) := by
      intro x
      show Ω₀.ι (q (y x)) = _
      rw [Scheme.fromSpecResidueField_apply]
      exact genericPoint_eq_of_isOpenImmersion Ω₀.ι
    have := hgen K _ hy
    exact (s3.isoPullback.hom.homeomorph.connectedSpace_iff).mpr this
  intro E _ y hy
  obtain ⟨y', hy'⟩ : ∃ y' : Spec (.of E) ⟶ Ω₀.toScheme, y' ≫ Ω₀.ι = y := by
    refine ⟨IsOpenImmersion.lift Ω₀.ι y ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hy x
  have hl : pullback.fst f₀ y ≫ f₀ = (pullback.snd f₀ y ≫ y') ≫ Ω₀.ι := by
    rw [Category.assoc, hy', pullback.condition]
  let h₁₁ := hpb.flip.lift (pullback.fst f₀ y) (pullback.snd f₀ y ≫ y') hl
  have s : IsPullback h₁₁ (pullback.snd f₀ y) (f₀ ∣_ Ω₀) y' := by
    refine IsPullback.of_right (h₁₂ := (f₀ ⁻¹ᵁ Ω₀).ι) (h₂₂ := Ω₀.ι) ?_
      (by simp [h₁₁]) hpb.flip
    rw [hy']
    simpa [h₁₁] using IsPullback.of_hasPullback f₀ y
  exact hGC.geometrically_connectedSpace y' h₁₁ _ s

end KLOS.Lsim

end
