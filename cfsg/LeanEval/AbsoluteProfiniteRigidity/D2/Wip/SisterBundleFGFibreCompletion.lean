module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleProfiniteBase

@[expose] public section

open CategoryTheory Group

namespace Submission.SisterBundleFGFibreCompletion

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.ContinuousProfiniteHopf
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleFiniteIndexCompletion
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase

noncomputable section

/-- Finite generation of the fibre intersection suffices to restrict a continuous
completion epimorphism to the fibres; no finite-index assumption on `J` is needed. -/
theorem exists_continuous_surjective_completionFibreIntersectionMap_of_fg
    (J : Subgroup (CyclicCoverGroup 1)) [Group.FG (fibreIntersection J)]
    (d : ℕ) (hd : d ≠ 0)
    (himage : Subgroup.map SemidirectProduct.rightHom J =
      (baseScaleHom d).range)
    (P : profiniteCompletion (CyclicCoverGroup 1) →* profiniteCompletion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    ∃ F : profiniteCompletion FibreGroup →* profiniteCompletion (fibreIntersection J),
      Continuous F ∧ Function.Surjective F := by
  let qG : CyclicCoverGroup 1 →* Z := SemidirectProduct.rightHom
  let qJ : J →* Z := normalizedSubgroupBaseHom J d hd himage
  let sG : Z →* CyclicCoverGroup 1 := SemidirectProduct.inr
  let sJ : Z →* J := normalizedSubgroupBaseSection J d hd himage
  have hsG : qG.comp sG = MonoidHom.id Z := by
    exact SemidirectProduct.rightHom_comp_inr
  have hsJ : qJ.comp sJ = MonoidHom.id Z :=
    normalizedSubgroupBaseHom_comp_section J d hd himage
  let : Group.FG qG.ker := rightHomKernel_fg
  let : Group.FG qJ.ker :=
    Group.fg_of_surjective
      (f := (normalizedKernelEquivFibreIntersection J d hd himage).symm.toMonoidHom)
      (normalizedKernelEquivFibreIntersection J d hd himage).symm.surjective
  let EFree : profiniteCompletion FibreGroup ≃ₜ* profiniteCompletion qG.ker :=
    completionContinuousMulEquivOfMulEquiv rightHomKernelEquivFibre.symm
  let ESource : profiniteCompletion FibreGroup ≃ₜ* (completionMap qG).hom.ker :=
    EFree.trans (completionKernelEquivOfSplitFG qG sG hsG)
  let EIntersection : profiniteCompletion (fibreIntersection J) ≃ₜ* profiniteCompletion qJ.ker :=
    completionContinuousMulEquivOfMulEquiv
      (normalizedKernelEquivFibreIntersection J d hd himage).symm
  let ETarget : profiniteCompletion (fibreIntersection J) ≃ₜ*
      (completionMap qJ).hom.ker :=
    EIntersection.trans (completionKernelEquivOfSplitFG qJ sJ hsJ)
  obtain ⟨f, hfcontinuous, hfsurjective⟩ :=
    exists_surjective_completionFibreKernelMap J d hd himage P
      hPcontinuous hPsurjective
  let F : profiniteCompletion FibreGroup →* profiniteCompletion (fibreIntersection J) :=
    ETarget.symm.toMonoidHom.comp (f.comp ESource.toMonoidHom)
  refine ⟨F, ?_, ?_⟩
  · exact ETarget.symm.continuous_toFun.comp
      (hfcontinuous.comp ESource.continuous_toFun)
  · exact ETarget.symm.surjective.comp
      (hfsurjective.comp ESource.surjective)

end

end Submission.SisterBundleFGFibreCompletion
