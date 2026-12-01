module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Global sections of a normal integral scheme are algebraically closed in the function field
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}}

/-- On a normal integral scheme with `Γ(X, ⊤)` a field, any element of the function field algebraic
over `Γ(X, ⊤)` is a global section. -/
theorem exists_germ_eq_of_isAlgebraic [IsIntegral X] (hX : IsNormalScheme X)
    (hΓ : IsField Γ(X, ⊤)) (a : X.functionField)
    (ha : letI := hΓ.toField
      letI : Algebra Γ(X, ⊤) X.functionField := (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
      IsAlgebraic Γ(X, ⊤) a) :
    ∃ b : Γ(X, ⊤), X.presheaf.germ ⊤ (genericPoint X) trivial b = a := by
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI := hΓ.toField
  letI : Algebra Γ(X, ⊤) X.functionField := (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
  have hint : IsIntegral Γ(X, ⊤) a := ha.isIntegral
  apply Scheme.exists_globalSection_of_forall_mem_range_stalk
  intro x
  haveI := (hX x).2
  letI : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
  haveI : IsScalarTower Γ(X, ⊤) (X.presheaf.stalk x) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun b => ?_
    exact (Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial b).symm.trans rfl
  have h2 := hint.tower_top (A := X.presheaf.stalk x)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := X.functionField)).mp h2
  exact ⟨y, hy⟩

end KLOS

end
