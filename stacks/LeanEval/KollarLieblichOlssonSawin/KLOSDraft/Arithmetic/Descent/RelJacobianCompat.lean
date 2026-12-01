module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4

set_option maxSynthPendingDepth 3

/-!
# Compatibility of stage-level `RelJacobianK` data
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Descent.Glue

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- Compatibility of two stages `L ⊆ L'`: the classes of `P0_L` pull back into `P0_{L'}` and `Φ`
commutes with the transition maps. -/
structure RelJacobianK.Compat (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    (R : RelJacobian h c) {L L' : Type u} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    [Algebra L L'] [IsScalarTower k L L'] (D : RelJacobianK h c R L) (D' : RelJacobianK h c R L') :
    Prop where
  P0_le : ∀ x ∈ D.P0, pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') x ∈ D'.P0
  Φ_nat : ∀ (x : D.P0), D'.Φ (Multiplicative.ofAdd ⟨pullbackPicardHom
      (baseChangeStageMap (j := j) (π := π) L L') (x : _), P0_le _ x.2⟩) =
    SecMap f R.J (IsScalarTower.toAlgHom k L L') (D.Φ (Multiplicative.ofAdd x))

end KLOS.Descent
end
