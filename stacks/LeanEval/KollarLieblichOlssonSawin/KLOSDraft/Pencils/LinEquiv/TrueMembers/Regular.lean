module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField

set_option maxSynthPendingDepth 3

/-!
# A rational function without poles is algebraic over `k`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.TrueMembers

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem isAlgebraic_of_no_poles (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ g : X.functionField, (∀ y : CodimOne X, 0 ≤ X.ord g y.1) → IsAlgebraic k g := by
  letI := functionFieldAlgebra f
  intro g hg
  have hc := isConstantField_constantField X hX.normal f
  obtain ⟨s, hs⟩ := (hc g).1 (Or.inl (fun y => hg y))
  haveI : IsScalarTower k (constantField f) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  haveI : Module.Finite k (constantField f) := inferInstance
  have h1 : IsAlgebraic k s := Algebra.IsAlgebraic.isAlgebraic s
  rw [← hs]
  exact (isAlgebraic_algebraMap_iff (algebraMap (constantField f) X.functionField).injective).2 h1

end KLOS.TrueMembers

end
