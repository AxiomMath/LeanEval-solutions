module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCyclicKernel
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCommutativeImageObstruction

@[expose] public section

/-! The exact represented sister intersection has a noncyclic free fibre kernel. -/

open Group

namespace Submission.Section7SisterNoncyclicFibre

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterCommutativeImageObstruction
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The degree kernel of every sister subgroup is free, even when it is not
finitely generated. -/
theorem degreeKernel_isFreeGroup (K : Subgroup (CyclicCoverGroup 1)) :
    IsFreeGroup (subgroupDegree K).ker := by
  let J : Subgroup (CyclicCoverGroup 1) := (subgroupDegree K).ker.map K.subtype
  have hJ : J ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  let : IsFreeGroup J := isFreeGroup_of_le_fibreKernel J hJ
  exact IsFreeGroup.ofMulEquiv
    ((subgroupDegree K).ker.equivMapOfInjective K.subtype Subtype.val_injective).symm

/-- For a noncommutative sister subgroup, its degree kernel cannot be cyclic. -/
theorem degreeKernel_not_isCyclic (K : Subgroup (CyclicCoverGroup 1))
    (hK : ¬ IsMulCommutative K) : ¬ IsCyclic (subgroupDegree K).ker :=
  fun hcyclic => hK (isMulCommutative_of_isCyclic_degreeKernel K hcyclic)

/-- The actual infinite representation image has noncyclic free fibre in
its sister intersection. -/
theorem representedSisterIntersection_degreeKernel_not_isCyclic
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    ¬ IsCyclic (subgroupDegree
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range)).ker :=
  degreeKernel_not_isCyclic _
    (representedSisterIntersection_not_isMulCommutative e rho hinfinite hlow)

/-- The same kernel is noncommutative.  This statement concerns the kernel,
not the abelianization of the entire sister intersection. -/
theorem representedSisterIntersection_degreeKernel_not_isMulCommutative
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    ¬ IsMulCommutative (subgroupDegree
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range)).ker := by
  intro hcomm
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  let : IsFreeGroup (subgroupDegree K).ker := degreeKernel_isFreeGroup K
  exact representedSisterIntersection_degreeKernel_not_isCyclic e rho hinfinite hlow
    (isCyclic_of_isFreeGroup_of_mul_commutative _ hcomm)

end

end Submission.Section7SisterNoncyclicFibre
