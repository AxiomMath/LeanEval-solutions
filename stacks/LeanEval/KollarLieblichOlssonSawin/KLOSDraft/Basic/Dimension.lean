module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm

set_option maxSynthPendingDepth 3

/-!
# Dimension of integral schemes projective over a field

* `KLOS.topologicalKrullDim_lt_top_of_isProjectiveHom`: finiteness of the dimension.
* `KLOS.topologicalKrullDim_eq_trdeg`: the dimension is the transcendence degree of the function
  field (the residue field at the generic point) over the base field.
* `KLOS.topologicalKrullDim_homeomorph`: a homeomorphism preserves the dimension.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- The dimension of an integral scheme projective over a field is finite. -/
theorem topologicalKrullDim_lt_top_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (hf : IsProjectiveHom f) [IsIntegral X] :
    topologicalKrullDim X < ⊤ :=
  have := locallyOfFiniteType_of_isProjectiveHom hf
  topologicalKrullDim_lt_top_of_isIntegral K f (𝟙 X)

/-- The dimension of an integral scheme locally of finite type over a field `K` is the
transcendence degree over `K` of its function field, i.e. of the residue field at the generic
point. -/
theorem topologicalKrullDim_eq_trdeg {X : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsIntegral X] :
    letI : Algebra K (X.residueField (genericPoint X)) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
    topologicalKrullDim X =
      (Cardinal.toENat (Algebra.trdeg K (X.residueField (genericPoint X))) : WithBot ℕ∞) :=
  topologicalKrullDim_eq_trdeg_residueField K X f _ (genericPoint_spec X)

/-- A homeomorphism preserves the topological Krull dimension. -/
theorem topologicalKrullDim_homeomorph {X Y : Scheme.{u}} (φ : X ≃ₜ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq φ φ.isHomeomorph

end KLOS

end
