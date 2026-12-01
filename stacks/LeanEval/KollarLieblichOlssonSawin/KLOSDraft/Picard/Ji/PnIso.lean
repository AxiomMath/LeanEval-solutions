module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

set_option maxSynthPendingDepth 3

/-!
# `Pn k m ≅ projectiveSpaceOver m (Spec k)` over `Spec k`

`Pn k m = Proj k[X₀,…,X_m]` is isomorphic, over `Spec k`, to the base-change model
`projectiveSpaceOver m (Spec k)` of projective space, via the comparison `projCompare` of
StacksDraft (an isomorphism by `isIso_projCompare`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `Pn.toSpec` is the structure morphism `projToSpecCoeff k m` of `Proj k[T₀,…,T_m]`. -/
theorem Pn.toSpec_eq (k : Type u) [Field k] (m : ℕ) :
    Pn.toSpec k m = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k m := by
  unfold Pn.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [GradedRing.projZeroRingHom']
  symm
  have hm : (MvPolynomial.C r : MvPolynomial (Fin (m + 1)) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k 0 := MvPolynomial.isHomogeneous_C _ _
  exact DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) hm

theorem pnIso_exists (k : Type u) [Field k] (m : ℕ) :
    ∃ e : Pn k m ≅ projectiveSpaceOver m (Spec (.of k)),
      e.hom ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = Pn.toSpec k m := by
  refine ⟨asIso (Stacks.AlgebraicGeometry.ProjPolyChart.projCompare k m), ?_⟩
  rw [Pn.toSpec_eq]
  exact Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_fst k m

end KLOS.Ji

end
