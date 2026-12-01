module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterDegreeSplitting
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterNoncyclicFibre
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeByCyclicFiniteKernel

@[expose] public section

/-! Finite generation of the actual sister-intersection free kernel. -/

open Group

namespace Submission.Section7SisterDegreeKernelFinite

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7CorrespondingSisterModelFromDichotomy
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeFiniteIndexSafe
open Submission.Section7SisterCyclicKernel
open Submission.Section7SisterDegreeSplitting
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionCompactCore
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterNoncyclicFibre
open Submission.SisterBundleMappingTorus

noncomputable section

/-- A finitely generated nonzero-degree sister subgroup with no two integral
homology directions has a finitely generated original degree kernel. -/
theorem degreeKernel_fg_of_not_twoHomology
    (K : Subgroup (CyclicCoverGroup 1)) [Group.FG K]
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker)
    (hnot : ¬ HasTwoIntegralHomologyDirections K) :
    Group.FG (subgroupDegree K).ker := by
  let : IsFreeGroup (subgroupDegree K).ker := degreeKernel_isFreeGroup K
  let : Group.FG (SisterDegreeSemidirect K hdegree) :=
    sisterDegreeSemidirect_fg K hdegree
  exact Submission.FreeByCyclicFiniteKernel.fg_of_not_twoHomology
    (zpowersHom (MulAut (subgroupDegree K).ker) (sisterKernelMonodromy K hdegree))
    (fun htwo => hnot ((sisterDegreeSemidirect_hasTwo_iff K hdegree).mp htwo))

/-- The low-index bound excludes two integral homology directions on the
actual represented sister intersection. -/
theorem representedSisterIntersection_not_twoHomology
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    ¬ HasTwoIntegralHomologyDirections
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range) := by
  intro htwoK
  let H : Subgroup rho.range := sisterSubgroup.subgroupOf rho.range
  let J : Subgroup sisterSubgroup := rho.range.subgroupOf sisterSubgroup
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv rho.range sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  have htwoH : HasTwoIntegralHomologyDirections H :=
    hasTwoIntegralHomologyDirections_of_mulEquiv (eHJ.trans eJK).symm htwoK
  exact not_hasTwoIntegralHomologyDirections_of_index_le_twelve e rho hlow H
    (sisterIntersection_index_le_twelve rho.range) htwoH

/-- Actual producer for the missing FG-fibre premise in the nonzero-degree
represented-image branch. -/
theorem representedSisterIntersection_degreeKernel_fg
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hdegree : ¬ cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range ≤
      (SemidirectProduct.rightHom : CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    Group.FG (subgroupDegree
      (cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range)).ker := by
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  let : Group.FG K := cyclicCoverModelIntersection_fg rho.range inferInstance
  exact degreeKernel_fg_of_not_twoHomology K hdegree
    (representedSisterIntersection_not_twoHomology e rho hlow)

end

end Submission.Section7SisterDegreeKernelFinite
