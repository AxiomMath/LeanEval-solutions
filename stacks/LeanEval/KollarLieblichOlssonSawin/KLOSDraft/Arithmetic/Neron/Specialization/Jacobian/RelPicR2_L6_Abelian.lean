module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs

set_option maxSynthPendingDepth 3

/-!
# Base change of an abelian scheme is an abelian scheme

(Copy of `KLOS.Descent.BaseChangeAbelian`, which cannot be imported here without an import cycle.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2.L6.Ab

variable {S T : Scheme.{u}} (g : T ⟶ S) (J : Over S) [GrpObj J]

instance pullbackGrp : GrpObj ((Over.pullback g).obj J) :=
  ((Over.pullback g).mapGrp.obj (.mk J)).grp

instance pullback_isCommMonObj [IsCommMonObj J] : IsCommMonObj ((Over.pullback g).obj J) :=
  Functor.isCommMonObj_obj (F := Over.pullback g) (M := J)

example : (Over.pullback g).LaxBraided := inferInstance
example : (Over.pullback g).Braided := inferInstance
example [Flat J.hom] : Flat ((Over.pullback g).obj J).hom := by
  show Flat (pullback.snd J.hom g); infer_instance
example [IsProper J.hom] : IsProper ((Over.pullback g).obj J).hom := by
  show IsProper (pullback.snd J.hom g); infer_instance
example [LocallyOfFinitePresentation J.hom] : LocallyOfFinitePresentation ((Over.pullback g).obj J).hom := by
  show LocallyOfFinitePresentation (pullback.snd J.hom g); infer_instance


theorem nonempty_pullback_iso_of_eq {a b : T ⟶ S} (h : a = b) :
    Nonempty ((Over.pullback a).obj J ≅ (Over.pullback b).obj J) := by
  subst h; exact ⟨Iso.refl _⟩

/-- the fibre of the base change at `y` is the field extension of the fibre at `g y`. -/
theorem fibre_pullback_iso (y : T) :
    Nonempty ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J) ≅
      (Over.pullback (Spec.map (g.residueFieldMap y))).obj
        ((Over.pullback (S.fromSpecResidueField (g y))).obj J)) := by
  obtain ⟨e⟩ := nonempty_pullback_iso_of_eq J
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y).symm
  exact ⟨((Over.pullbackComp (T.fromSpecResidueField y) g).app J).symm ≪≫ e ≪≫
    (Over.pullbackComp (Spec.map (g.residueFieldMap y)) (S.fromSpecResidueField (g y))).app J⟩


theorem isProperVariety_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (f : Y ⟶ Spec (.of k)) [IsProperVariety k f] : IsProperVariety k (e ≫ f) := by
  haveI : Nonempty X := (inferInstance : Nonempty (Y)).elim fun y => ⟨inv e y⟩
  haveI : IsIntegral X := isIntegral_of_isOpenImmersion e
  haveI : IsVariety k (e ≫ f) := ⟨⟩
  haveI : IsProper (e ≫ f) := inferInstance
  exact ⟨⟩

theorem geometricallyIntegral_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (f : Y ⟶ Spec (.of k)) [GeometricallyIntegral f] : GeometricallyIntegral (e ≫ f) := by
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso (@GeometricallyIntegral) e f).mpr ‹_›

theorem isAbelianScheme_pullback [IsAbelianScheme J] : IsAbelianScheme ((Over.pullback g).obj J) := by
  haveI : Flat ((Over.pullback g).obj J).hom := by
    show Flat (pullback.snd J.hom g); infer_instance
  haveI : IsProper ((Over.pullback g).obj J).hom := by
    show IsProper (pullback.snd J.hom g); infer_instance
  haveI : LocallyOfFinitePresentation ((Over.pullback g).obj J).hom := by
    show LocallyOfFinitePresentation (pullback.snd J.hom g); infer_instance
  refine { fibre_isAbelianVariety := fun y => ?_ }
  obtain ⟨e⟩ := fibre_pullback_iso g J y
  letI : Algebra (S.residueField (g y)) (T.residueField y) :=
    (g.residueFieldMap y).hom.toAlgebra
  haveI h1 : IsAbelianVariety (S.residueField (g y))
      ((Over.pullback (S.fromSpecResidueField (g y))).obj J) :=
    IsAbelianScheme.fibre_isAbelianVariety (G := J) (g y)
  have h2 := AlgebraicGeometry.isAbelianVariety_pullbackObj (k := S.residueField (g y))
    (K := T.residueField y) ((Over.pullback (S.fromSpecResidueField (g y))).obj J)
  have hw : e.hom.left ≫ ((Over.pullback (Spec.map (g.residueFieldMap y))).obj
        ((Over.pullback (S.fromSpecResidueField (g y))).obj J)).hom =
      ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J)).hom :=
    Over.w e.hom
  haveI : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  refine @IsAbelianVariety.mk _ _ _ _ ?_ ?_
  · show IsProperVariety _ ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J)).hom
    rw [← hw]
    have h3 : IsProperVariety (T.residueField y) ((Over.pullback (Spec.map (g.residueFieldMap y))).obj ((Over.pullback (S.fromSpecResidueField (g y))).obj J)).hom := h2.toIsProperVariety
    exact @isProperVariety_of_iso _ _ _ _ e.hom.left _ _ h3
  · show GeometricallyIntegral ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J)).hom
    rw [← hw]
    have h4 : GeometricallyIntegral ((Over.pullback (Spec.map (g.residueFieldMap y))).obj ((Over.pullback (S.fromSpecResidueField (g y))).obj J)).hom := h2.toGeometricallyIntegral
    exact @geometricallyIntegral_of_iso _ _ _ _ e.hom.left _ _ h4

end KLOS.Neron.Spec.R2.L6.Ab
end
