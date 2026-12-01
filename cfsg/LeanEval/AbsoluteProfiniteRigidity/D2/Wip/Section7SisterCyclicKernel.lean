module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.ProjectiveNoInversion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.ProjectiveSpecialLinearMap
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CyclicNormalSubgroupCentral
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCommutativeHomology

@[expose] public section

/-! A cyclic degree kernel forces a subgroup of the sister group to be commutative. -/

namespace Submission.Section7SisterCyclicKernel

open Polynomial
open Submission.BianchiPresentationGenerators
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterCommutativeHomology
open Submission.SisterBundleMappingTorus

noncomputable section

abbrev BianchiField := SplittingField (X ^ 2 + C (3 : ℚ))

/-- Faithful projective representation of the sister mapping-torus model over
its actual benchmark number field. -/
def sisterFieldRepresentation : CyclicCoverGroup 1 →*
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) BianchiField :=
  ((Submission.ProjectiveSpecialLinearMap.projectiveMap (algebraMap R3 BianchiField)).comp
    sisterSubgroup.subtype).comp cyclicCoverToHolonomy

theorem sisterFieldRepresentation_injective :
    Function.Injective sisterFieldRepresentation :=
  ((Submission.ProjectiveSpecialLinearMap.projectiveMap_injective _
    (show Function.Injective (algebraMap R3 BianchiField) from Subtype.val_injective)).comp Subtype.val_injective).comp
      cyclicCoverToHolonomy_injective

/-- No nontrivial sister element is conjugate to its inverse. -/
theorem sister_eq_one_of_conj_eq_inv (x y : CyclicCoverGroup 1)
    (h : x * y * x⁻¹ = y⁻¹) : y = 1 :=
  Submission.ProjectiveNoInversion.eq_one_of_conj_eq_inv
    sisterFieldRepresentation sisterFieldRepresentation_injective
    cyclicCover_eq_one_of_isOfFinOrder x y h

/-- The restriction of the bundle degree map to a subgroup. -/
abbrev subgroupDegree (K : Subgroup (CyclicCoverGroup 1)) : K →* Multiplicative ℤ :=
  (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Multiplicative ℤ).comp K.subtype

/-- A cyclic fibre kernel is central, and the cyclic degree quotient then
forces commutativity of the subgroup. -/
theorem isMulCommutative_of_isCyclic_degreeKernel
    (K : Subgroup (CyclicCoverGroup 1))
    (hcyclic : IsCyclic (subgroupDegree K).ker) : IsMulCommutative K := by
  let := hcyclic
  apply (subgroupDegree K).isMulCommutative_of_isCyclic_of_ker_le_center
  apply Submission.CyclicNormalSubgroupCentral.le_center_of_isCyclic
  · intro x hx
    apply Subtype.ext
    exact cyclicCover_eq_one_of_isOfFinOrder (d := 1) (x : CyclicCoverGroup 1)
      (K.subtype.isOfFinOrder hx)
  · intro x y h
    apply Subtype.ext
    apply sister_eq_one_of_conj_eq_inv (x : CyclicCoverGroup 1) (y : CyclicCoverGroup 1)
    exact congrArg (fun z : K => (z : CyclicCoverGroup 1)) h

end

end Submission.Section7SisterCyclicKernel
