module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product

set_option maxSynthPendingDepth 3

/-!
# The square of an abelian scheme is an abelian scheme

`𝒥 ⊗ 𝒥 = 𝒥 ×_S 𝒥` is an abelian scheme when `𝒥` is: flatness, properness and finite presentation
are stable under base change and composition, and the fibre of `𝒥 ⊗ 𝒥` at `x` is the product of two
copies of the fibre of `𝒥`, an abelian variety.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron

theorem isProperVariety_of_iso' {k : Type u} [Field k] {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (f : Y ⟶ Spec (.of k)) [IsProperVariety k f] : IsProperVariety k (e ≫ f) := by
  haveI : Nonempty X := (inferInstance : Nonempty (Y)).elim fun y => ⟨inv e y⟩
  haveI : IsIntegral X := isIntegral_of_isOpenImmersion e
  haveI : IsVariety k (e ≫ f) := ⟨⟩
  haveI : IsProper (e ≫ f) := inferInstance
  exact ⟨⟩

theorem geometricallyIntegral_of_iso' {k : Type u} [Field k] {X Y : Scheme.{u}} (e : X ⟶ Y)
    [IsIso e] (f : Y ⟶ Spec (.of k)) [GeometricallyIntegral f] : GeometricallyIntegral (e ≫ f) := by
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyIntegral) e f).mpr ‹_›

/-- The square `𝒥 ⊗ 𝒥` of an abelian scheme `𝒥` over `S` is an abelian scheme. -/
theorem isAbelianScheme_tensor {S : Scheme.{u}} (J : Over S) [GrpObj J] [IsAbelianScheme J] :
    IsAbelianScheme (J ⊗ J) := by
  haveI : IsCommMonObj (J ⊗ J) := inferInstance
  haveI : Flat (J ⊗ J).hom := inferInstanceAs (Flat (pullback.fst J.hom J.hom ≫ J.hom))
  haveI : IsProper (J ⊗ J).hom := inferInstanceAs (IsProper (pullback.fst J.hom J.hom ≫ J.hom))
  haveI : LocallyOfFinitePresentation (J ⊗ J).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst J.hom J.hom ≫ J.hom))
  refine { fibre_isAbelianVariety := fun x => ?_ }
  set F := Over.pullback (S.fromSpecResidueField x)
  letI : GrpObj (F.obj J) := (F.mapGrp.obj (.mk J)).grp
  haveI h1 : IsAbelianVariety (S.residueField x) (F.obj J) :=
    IsAbelianScheme.fibre_isAbelianVariety (G := J) x
  have h2 : IsAbelianVariety (S.residueField x) (F.obj J ⊗ F.obj J) := inferInstance
  let e : F.obj (J ⊗ J) ≅ F.obj J ⊗ F.obj J := (Functor.Monoidal.μIso F J J).symm
  have hw : e.hom.left ≫ (F.obj J ⊗ F.obj J).hom = (F.obj (J ⊗ J)).hom := Over.w e.hom
  haveI : IsIso e.hom.left := inferInstance
  refine @IsAbelianVariety.mk _ _ _ _ ?_ ?_
  · show IsProperVariety _ (F.obj (J ⊗ J)).hom
    rw [← hw]
    exact @isProperVariety_of_iso' _ _ _ _ e.hom.left _ _ h2.toIsProperVariety
  · show GeometricallyIntegral (F.obj (J ⊗ J)).hom
    rw [← hw]
    exact @geometricallyIntegral_of_iso' _ _ _ _ e.hom.left _ _ h2.toGeometricallyIntegral

end KLOS.Neron
end
