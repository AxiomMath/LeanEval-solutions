module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# The constant field of an `NPVar` is `k` (helper for `isConstantField_of_npVar`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Pdeg

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem isConstantField_of_npVar' (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    IsConstantField X k := by
  haveI := hX.isProper
  letI := functionFieldAlgebra f
  haveI : IsScalarTower k (constantField f) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hκ := isConstantField_constantField X hX.normal f
  intro g
  rw [hκ g]
  constructor
  · rintro ⟨s, rfl⟩
    refine hX.algClosed _ ?_
    have : IsIntegral k s := Algebra.IsIntegral.isIntegral s
    exact (this.map (IsScalarTower.toAlgHom k (constantField f) X.functionField)).isAlgebraic
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap k (constantField f) c, (IsScalarTower.algebraMap_apply k _ _ c).symm⟩

end KLOS.Pdeg

end
