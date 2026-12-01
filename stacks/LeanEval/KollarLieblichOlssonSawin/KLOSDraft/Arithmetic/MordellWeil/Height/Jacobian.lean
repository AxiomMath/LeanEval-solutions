module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# The Jacobian over a non-closed field as an abelian variety with the right `L`-points

Node `J-model` of `blueprint/B-MWheight.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.MordellWeil.Height

/-- (J-model) **`Pic⁰` of a pointed smooth projective geometrically irreducible curve `C/L` is
the group of `L`-points of an abelian variety over `L`** (the Jacobian).  StacksDraft has this
for `L` separably closed (`Stacks.PicardFunctor.isAbelianVariety_jacobian`, using the Picard scheme
`PicardScheme/CurvePicard/Representability`, `jacobianPointsAddEquiv` for `J(L) ≃+ Pic⁰(C)`); the
node is the general-field case: `Pic⁰_{C/L}` is representable and smooth proper connected (as for
`L^sep`, smoothness and properness descend along `L^sep/L`, and a connected group scheme with a
rational point — the neutral section — is geometrically connected). -/
theorem exists_abelianVariety_model (L : Type u) [Field L] (C : Scheme.{u}) (f : C ⟶ Spec (.of L))
    [IsCurve L f] [IsProper f] [Smooth f] [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (A : Over (Spec (.of L))) (_ : GrpObj A) (_ : IsAbelianVariety L A),
      Nonempty (Additive (𝟙_ (Over (Spec (.of L))) ⟶ A) ≃+ picardDegreeZero L f hdim) := by
  obtain ⟨J, _, _, _, h⟩ := KLOS.MordellWeil.Jacobian.exists_abelianVariety_homPoints L C f hdim σ hσ
  exact ⟨J, inferInstance, inferInstance, h⟩

end KLOS.MordellWeil.Height

end
