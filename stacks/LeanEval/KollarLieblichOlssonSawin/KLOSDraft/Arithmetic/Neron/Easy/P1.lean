module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

set_option maxSynthPendingDepth 3

/-!
# Basic facts on `ℙ¹_k` and open subschemes (helpers for Néron nodes N0, N2c)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U : Scheme.{u}} {j : U ⟶ P1 k}

instance : IsIntegral (P1 k) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `P1.toSpec` is the structure morphism `projToSpecCoeff k 1` of `Proj k[T₀, T₁]`. -/
theorem P1.toSpec_eq :
    P1.toSpec k = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1 := by
  unfold P1.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [GradedRing.projZeroRingHom']
  symm
  have hm : (MvPolynomial.C r : MvPolynomial (Fin 2) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin 2) k 0 := MvPolynomial.isHomogeneous_C _ _
  exact DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule (Fin 2) k) hm

instance : LocallyOfFiniteType (P1.toSpec k) := by
  have := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  rw [P1.toSpec_eq]; infer_instance

theorem isIntegral_of_openImmersion [IsOpenImmersion j] [Nonempty U] : IsIntegral U :=
  isIntegral_of_isOpenImmersion j

end KLOS.Neron

end
