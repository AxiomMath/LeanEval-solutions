module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinateSquare

set_option maxSynthPendingDepth 3

/-!
# Bridge between the polynomial model `Proj k[x]` and the integral model `Proj ℤ[T]`

`(Proj.map ψ).appLE D₊(T_a) D₊(x_a)` sends the ratio `T_j/T_a` to the section `x_j/x_a`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.V2

attribute [local instance] MvPolynomial.gradedAlgebra

open KLOS.Neron Stacks.ProjectiveFromSections Stacks.SectionsToProjectiveSpace
  Stacks.AlgebraicGeometry.ProjPolyChart
  Stacks.TwistPullbackPinned

variable {k : Type u} [Field k] {m : ℕ}

theorem pnE_hom_comp_toIntegral (k : Type u) [Field k] (m : ℕ) :
    (pnE k m).hom ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      Proj.map (integralGradedHom k m)
        (Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m) := by
  have h1 := Stacks.AlgebraicGeometry.ProjPolyChart.projCompare_snd k m
  rw [Stacks.AlgebraicGeometry.ProjectiveSpaceCoordinateSquare.coordinateProjMap_eq_projMap] at h1
  exact h1

theorem appLE_projMap_ratioFn (a j : Fin (m + 1))
    (h : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
        (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k) ≤
      (Proj.map (integralGradedHom k m)
        (Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m)) ⁻¹ᵁ
        Proj.basicOpen (coordGrading.{u} m) (MvPolynomial.X a)) :
    (Proj.map (integralGradedHom k m)
        (Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m)).appLE
      (Proj.basicOpen (coordGrading.{u} m) (MvPolynomial.X a))
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
        (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k)) h
      ((Proj.awayToSection (coordGrading.{u} m) (MvPolynomial.X a)).hom (coordFrac a j)) =
    sec (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a) := by
  have hψ := Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m
  have gen : ∀ (t : MvPolynomial (Fin (m + 1)) k)
      (e : integralGradedHom k m (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) (ULift.{u} ℤ)) = t)
      (ht : t.IsHomogeneous 1)
      (h' : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) t ≤
        (Proj.map (integralGradedHom k m) hψ) ⁻¹ᵁ
          Proj.basicOpen (coordGrading.{u} m) (MvPolynomial.X a)),
      (Proj.map (integralGradedHom k m) hψ).appLE
        (Proj.basicOpen (coordGrading.{u} m) (MvPolynomial.X a))
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) t) h'
        ((Proj.awayToSection (coordGrading.{u} m) (MvPolynomial.X a)).hom (coordFrac a j)) =
      sec (F := MvPolynomial.X j) (G := t) (MvPolynomial.isHomogeneous_X k j) ht := by
    intro t e ht h'
    subst e
    have := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE (integralGradedHom k m) hψ
      (X_mem_one _ _ a)) (coordFrac a j)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at this
    refine this.trans ?_
    unfold sec
    refine congrArg (ConcreteCategory.hom (Proj.awayToSection _ _)) ?_
    apply HomogeneousLocalization.val_injective
    unfold coordFrac
    erw [HomogeneousLocalization.Away.map_mk]
    simp [HomogeneousLocalization.Away.mk]
  exact gen _ (integralGradedHom_X a) (MvPolynomial.isHomogeneous_X k a) h

end KLOS.Ji.V2

end
