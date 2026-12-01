module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import StacksFrontier.AlgebraicGeometry.PicardBaseChange.Injectivity
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

set_option maxSynthPendingDepth 3

/-!
# G1a: `Pic(X) → Pic(X_M)` is injective for `X` proper over a field `L` and `L ⊂ M`

Route: Stacks Tag 0CC5 (`injective_picardPullback_of_finiteDimensional`), since `H⁰(X, 𝒪_X)` is
finite dimensional over `L` for `X` proper.  Transported along an arbitrary pullback square
(`injective_pullbackPicardHom_of_isPullback`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

theorem injective_pullbackPicardHom_fst {L M : Type u} [Field L] [Field M] (ρ : L →+* M)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of L)) [IsProper f] :
    Function.Injective (pullbackPicardHom (pullback.fst f (Spec.map (CommRingCat.ofHom ρ)))) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hfd : letI := Stacks.AlgebraicGeometry.PicardBaseChange.globalSectionsAlgebra f
      FiniteDimensional L Γ(X, ⊤) := by
    letI : Algebra L Γ(X, ⊤) := Stacks.AlgebraicGeometry.PicardBaseChange.globalSectionsAlgebra f
    have := forall_finiteDimensional_cohomologyOverField_unit L f 0
    exact Module.Finite.equiv (cohomologyOverFieldZeroIsoSections L f
      (SheafOfModules.unit X.ringCatSheaf)).toLinearEquiv
  have := Stacks.AlgebraicGeometry.PicardBaseChange.injective_picardPullback_of_finiteDimensional
    X ρ f hfd
  intro x y hxy
  apply this
  simpa [DegConst.pullbackPicardHom_eq_schemePullbackClass] using hxy

end KLOS.Neron.Spec.R2

end
