module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Yoneda

set_option maxSynthPendingDepth 3

/-!
# The generic fibre of spreading data for an abelian variety is geometrically integral
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2d

open KLOS.MordellWeil.Weak

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K'] {R₁ : Type u} [CommRing R₁]
  [Algebra R₁ K']

/-- **(E2d-generic, EXTERNAL)** `D.gen` identifies the functors of points of `𝒢_{K'}` and `A_{K'}`
on `K'`-algebras (naturally), hence (Yoneda on affine schemes, the affines being dense in
schemes) `𝒢_{K'} ≅ A_{K'}` over `K'`; the latter is geometrically integral (Stacks 0BFB), and so
is the former. -/
theorem genericFibre_geometricallyIntegral (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [AlgebraicGeometry.IsAbelianVariety K A] (D : SpreadData K' R₁ A)
    [LocallyOfFinitePresentation D.𝒢.hom] [QuasiCompact D.𝒢.hom] [QuasiSeparated D.𝒢.hom] :
    GeometricallyIntegral (restrictGrpObj K' D.𝒢).hom := by
  haveI : GeometricallyIntegral (restrictGrpObj K' A).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom (specAlg K K')))
  haveI : QuasiCompact (restrictGrpObj K' D.𝒢).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd D.𝒢.hom (specAlg R₁ K')))
  let E := E2c.specPtsIso A D
  let e := isoOfPtsIso E
  have h1 : e.hom ≫ (restrictGrpObj K' A).hom = (restrictGrpObj K' D.𝒢).hom :=
    isoOfPtsIso_hom_comp E
  rw [← h1]
  haveI : MorphismProperty.RespectsIso (@GeometricallyIntegral : MorphismProperty Scheme) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.RespectsIso.precomp (@GeometricallyIntegral : MorphismProperty Scheme) e.hom _ ‹GeometricallyIntegral (restrictGrpObj K' A).hom›

end KLOS.MordellWeil.Weak.Spreading.E2d

end
