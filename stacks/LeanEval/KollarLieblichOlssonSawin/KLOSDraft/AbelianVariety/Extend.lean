module

public import StacksFrontier.AlgebraicGeometry.Curves.RationalMapExtension
public import StacksFrontier.AlgebraicGeometry.F6Rank89.ExtendRationalMap
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.WeilDescent

set_option maxSynthPendingDepth 3

/-!
# AV-D: extension of rational maps and homomorphisms into abelian varieties

* `KLOS.AV.exists_unique_hom_of_rationalMap_curve`: a rational map from a normal curve over `L`
  to an abelian variety extends uniquely to a morphism (valuative criterion; StacksDraft
  `toRationalMap_bijective`).
* `KLOS.AV.weil_extension`: **Weil's extension theorem**, a rational map from a smooth variety to
  an abelian variety is defined everywhere.

See `blueprint/B-AV-extend.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- A rational map from a normal curve over `L` to an abelian variety over `L` is the rational map
of a unique morphism. -/
theorem exists_unique_hom_of_rationalMap_curve {L : Type u} [Field L]
    (C A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A]
    [IsCurve L C.hom] [IsNormal C.left]
    (f : Scheme.RationalMap C.left A.left) [f.IsOver (Spec (.of L))] :
    ∃! φ : C ⟶ A, φ.left.toRationalMap = f := by
  obtain ⟨φ, hφ⟩ := (toRationalMap_bijective L C A).2 ⟨f, inferInstance⟩
  refine ⟨φ, congrArg Subtype.val hφ, fun ψ hψ => ?_⟩
  exact (toRationalMap_bijective L C A).1 (Subtype.ext (hψ.trans (congrArg Subtype.val hφ).symm))

/-- **Weil's extension theorem.** A rational map from a smooth variety over `L` to an abelian
variety over `L` is defined everywhere: a partial map defined on a dense open subscheme extends to
a morphism on the whole variety. -/
theorem weil_extension {L : Type u} [Field L]
    (X A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A]
    [IsSmoothVariety L X.hom] [GeometricallyIntegral X.hom]
    (f : X.left.PartialMap A.left) [f.IsOver (Spec (.of L))] :
    ∃ φ : X ⟶ A, f.domain.ι ≫ φ.left = f.hom :=
  weil_extension_general X A f

end KLOS.AV

end
