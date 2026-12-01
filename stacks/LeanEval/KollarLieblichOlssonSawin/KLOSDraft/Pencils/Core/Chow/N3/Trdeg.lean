module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

set_option maxSynthPendingDepth 3

/-!
# N3: the function field of an integral curve has transcendence degree one
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N3

/-- An integral scheme of dimension one, locally of finite type over `k`, has function field of
transcendence degree one. -/
theorem trdeg_functionField_eq_one {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (gC : C ⟶ Spec (.of k)) [LocallyOfFiniteType gC] (hdim : topologicalKrullDim C = 1) :
    letI := KLOS.functionFieldAlgebra gC
    Algebra.trdeg k C.functionField = 1 := by
  letI : Algebra k (C.residueField (genericPoint C)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gC.appTop ≫ C.Γevaluation (genericPoint C)).hom.toAlgebra
  letI := KLOS.functionFieldAlgebra gC
  have h := topologicalKrullDim_eq_trdeg_residueField k C gC (genericPoint C) (genericPoint_spec C)
  rw [hdim] at h
  have h1 : (1 : ℕ∞) = Cardinal.toENat (Algebra.trdeg k (C.residueField (genericPoint C))) :=
    mod_cast h
  have h2 : Algebra.trdeg k (C.residueField (genericPoint C)) = 1 := by simpa using h1.symm
  rw [← h2]
  have hcompat : ∀ a : k, genericResidueEquiv C (algebraMap k C.functionField a) =
      algebraMap k (C.residueField (genericPoint C)) a := fun a => rfl
  exact (AlgEquiv.trdeg_eq (AlgEquiv.ofRingEquiv hcompat))

end KLOS.Chow.N3

end
