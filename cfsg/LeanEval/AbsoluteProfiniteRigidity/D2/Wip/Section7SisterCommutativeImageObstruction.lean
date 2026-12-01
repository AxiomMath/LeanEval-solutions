module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCommutativeHomology
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CorrespondingSisterModelFromDichotomy

@[expose] public section

/-! The sister intersection of an actual completion-corresponding image is
noncommutative: the low-index bound excludes the commutative homology case. -/

open Group

namespace Submission.Section7SisterCommutativeImageObstruction

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7CorrespondingSisterModelFromDichotomy
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeFiniteIndexSafe
open Submission.Section7SisterCommutativeHomology
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The low-index homology bound excludes a commutative sister intersection
for every infinite representation image of a completion competitor. -/
theorem representedSisterIntersection_not_isMulCommutative
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    ¬ IsMulCommutative
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range) := by
  intro hcomm
  let H : Subgroup rho.range := sisterSubgroup.subgroupOf rho.range
  let J : Subgroup sisterSubgroup := rho.range.subgroupOf sisterSubgroup
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv rho.range sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  have htwoK : HasTwoIntegralHomologyDirections K :=
    sisterIntersection_hasTwo_of_commutative rho.range inferInstance
      hinfinite (representationRange_exceptional_abelianization e rho) hcomm
  have htwoH : HasTwoIntegralHomologyDirections H :=
    hasTwoIntegralHomologyDirections_of_mulEquiv (eHJ.trans eJK).symm htwoK
  exact not_hasTwoIntegralHomologyDirections_of_index_le_twelve e rho hlow H
    (sisterIntersection_index_le_twelve rho.range) htwoH

end

end Submission.Section7SisterCommutativeImageObstruction
