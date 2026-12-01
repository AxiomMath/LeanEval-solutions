module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Main

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The LeanEval problem `kollar_lieblich_olsson_sawin`

The statement of `LeanEval/AlgebraicGeometry/TopologicalReconstruction.lean` of
https://github.com/leanprover/lean-eval, verbatim (same namespace, names and binders; the
definitions it uses are in `KLOSDraft.LeanEval.Defs`, also verbatim), proved from `KLOS.main`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace KLOS.LeanEvalDefs

universe u

/-- Theorem 1.4.3 in the reference. -/
theorem kollar_lieblich_olsson_sawin (X Y : Scheme.{u}) (K L : Type u)
    [Field K] [Field L] [CharZero K] [CharZero L] [IrreducibleSpace X] [IrreducibleSpace Y]
    (norm_X : IsNormalScheme X) (f : X ⟶ Spec (.of K)) (proj_f : IsProjectiveHom f)
    (norm_Y : IsNormalScheme Y) (g : Y ⟶ Spec (.of L)) (proj_g : IsProjectiveHom g)
    (h : 4 ≤ topologicalKrullDim X ∨
      (3 ≤ topologicalKrullDim X ∧ Algebra.EssFiniteType ℚ K ∧ Algebra.EssFiniteType ℚ L) ∨ 
      (2 ≤ topologicalKrullDim X ∧ Uncountable K ∧ Uncountable L))
    (homeo : X ≃ₜ Y) : ∃ iso : X ≅ Y, (iso.hom : X → Y) = homeo :=
  KLOS.main X Y K L norm_X f proj_f norm_Y g proj_g h homeo

end KLOS.LeanEvalDefs

end
