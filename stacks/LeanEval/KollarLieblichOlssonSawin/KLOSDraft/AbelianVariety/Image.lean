module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageGroup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageGeom

set_option maxSynthPendingDepth 3

/-!
# B1: the image of a homomorphism of abelian varieties (node AV-B, `blueprint/B-AV.md`)

Construction: the scheme-theoretic image `Z` of `φ`. The group structure comes from
`SubGrp.lean` (the points of `Z` form a subgroup of the points of `B`, by the lifting property of
closed immersions along scheme-theoretically dominant morphisms `A ×ₗ A ⟶ Z ×ₗ Z`); geometric
integrality and properness from `ImageGeom.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace KLOS.AV

/-- **B1.** The scheme-theoretic image of a homomorphism `φ : A ⟶ B` of abelian varieties is an
abelian subvariety: `φ` factors as a surjective homomorphism `p : A ⟶ C` followed by a closed
immersion homomorphism `i : C ⟶ B` from an abelian variety `C`. -/
theorem exists_image {L : Type u} [Field L] [CharZero L] (A B : Ob L) [GrpObj A] [GrpObj B]
    [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B) [IsMonHom φ] :
    ∃ (C : Ob L) (_ : GrpObj C) (_ : IsAbelianVariety L C) (p : A ⟶ C) (i : C ⟶ B)
      (_ : IsMonHom p) (_ : IsMonHom i), Function.Surjective p.left ∧
        IsClosedImmersion i.left ∧ p ≫ i = φ := by
  haveI : IsProper A.hom := inferInstance
  haveI : IsProper B.hom := inferInstance
  haveI : GeometricallyIntegral A.hom := inferInstance
  obtain ⟨g, hi, hp⟩ := exists_grpObj_image φ
  haveI : GeometricallyIntegral (imageObj φ).hom := geometricallyIntegral_image φ
  haveI : IsIntegral (imageObj φ).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (imageObj φ).hom
  haveI : LocallyOfFiniteType (imageObj φ).hom :=
    inferInstanceAs (LocallyOfFiniteType (φ.left.imageι ≫ B.hom))
  haveI : IsVariety L (imageObj φ).hom := {}
  haveI : IsProperVariety L (imageObj φ).hom := {}
  haveI : IsAbelianVariety L (imageObj φ) := {}
  exact ⟨imageObj φ, g, inferInstance, toImageHom φ, imageHom φ, hp, hi, toImageHom_surjective φ,
    inferInstance, toImageHom_imageHom φ⟩

end KLOS.AV

end
