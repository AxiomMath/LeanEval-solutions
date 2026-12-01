module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeSisterCollapse
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCompletionEquivalence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterFibreIntersectionTop

@[expose] public section

open Group

namespace Submission.Section7SisterFibreFromModel

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7RelativeSisterCollapse
open Submission.Section7SisterCompletionEquivalence
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleMappingTorus
open Submission.SisterFibreIntersectionTop

noncomputable section

/-- Once the corresponding subgroup has been selected as the sister model,
the induced completion epimorphism and the free-fibre mod-two gap force the
literal image-side sister intersection to contain the whole fibre. -/
theorem sisterIntersectionContainsFibre_of_model
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3)
    [(rho.range.subgroupOf sisterSubgroup).FiniteIndex]
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1)
    (hmodel : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range))) :
    SemidirectProduct.inl.range ≤
      Subgroup.map eSister.toMonoidHom
        (rho.range.subgroupOf sisterSubgroup) := by
  let K : Subgroup rho.range :=
    sisterSubgroup.subgroupOf rho.range
  let J : Subgroup sisterSubgroup :=
    rho.range.subgroupOf sisterSubgroup
  let J' : Subgroup (CyclicCoverGroup 1) :=
    Subgroup.map eSister.toMonoidHom J
  let H : Subgroup PSL3 :=
    correspondingFiniteIndexSubgroup e rho K
  letI : J.FiniteIndex := by
    dsimp only [J]
    infer_instance
  have hJ'index : J'.index ≠ 0 := by
    change (Subgroup.map eSister.toMonoidHom J).index ≠ 0
    rw [Subgroup.index_map_of_bijective
      eSister.bijective J]
    exact Subgroup.FiniteIndex.index_ne_zero
  letI : J'.FiniteIndex := Subgroup.finiteIndex_iff.mpr hJ'index
  let eSource : profiniteCompletion H ≃ₜ*
      profiniteCompletion (CyclicCoverGroup 1) :=
    correspondingSisterCompletionEquivOfModel12F
      e rho hmodel eSister
  let eTarget : K ≃* J' :=
    (subgroupOfSwapEquiv sisterSubgroup rho.range).trans
      (eSister.subgroupMap J)
  let ETarget : profiniteCompletion K ≃ₜ* profiniteCompletion J' :=
    completionContinuousMulEquivOfMulEquiv eTarget
  let P : profiniteCompletion H →* profiniteCompletion J' :=
    ETarget.toMonoidHom.comp (correspondingCompletionMap e rho K)
  have hPcontinuous : Continuous P :=
    ETarget.continuous_toFun.comp
      (correspondingCompletionMap_continuous e rho K)
  have hPsurjective : Function.Surjective P :=
    ETarget.surjective.comp
      (correspondingCompletionMap_surjective e rho K)
  exact fibre_range_le_of_sourceCompletionEquiv_of_continuous_completionEpi
    J' eSource P hPcontinuous hPsurjective

/-- Finite index of the literal sister intersection already forces finite
index of the whole represented range.  This isolates the exact algebraic
consequence for which the compact-core argument was previously used. -/
theorem representationRange_finiteIndex_of_sisterIntersection_finiteIndex
    {Lambda : Type} [Group Lambda] (rho : Lambda →* PSL3)
    [(rho.range.subgroupOf sisterSubgroup).FiniteIndex] :
    rho.range.FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  have hintersection :
      rho.range.relIndex sisterSubgroup ≠ 0 := by
    change (rho.range.subgroupOf sisterSubgroup).index ≠ 0
    exact Subgroup.FiniteIndex.index_ne_zero
  have hsister : sisterSubgroup.relIndex (⊤ : Subgroup PSL3) ≠ 0 := by
    simpa only [Subgroup.relIndex_top_right] using
      sisterSubgroup_index_ne_zero
  simpa only [Subgroup.relIndex_top_right] using
    Subgroup.relIndex_ne_zero_trans hintersection hsister

end

end Submission.Section7SisterFibreFromModel
