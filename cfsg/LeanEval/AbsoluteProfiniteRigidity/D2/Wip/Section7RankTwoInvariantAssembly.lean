module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFibreRankTwo
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterSubgroupFiniteIndex

@[expose] public section

/-! The exact rigidity assembly needs only the rank-two invariant-subgroup
case, since completion correspondence already determines the fibre rank. -/

namespace Submission.Section7RankTwoInvariantAssembly

open Group
open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open AbsoluteProfiniteRigidity.BianchiRigidityAssembly
open Submission.BianchiPresentationGenerators
open Submission.ContinuousProfiniteHopf
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7CorrespondingSisterModelFromDichotomy
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeSisterCollapse
open Submission.Section7RelativeSisterModelAssembly
open Submission.Section7RelativeSisterModelTransport
open Submission.Section7SisterCompletionEquivalence
open Submission.Section7SisterCommutativeImageObstruction
open Submission.Section7SisterDegreeKernelFinite
open Submission.Section7SisterFibreFiniteInvariant
open Submission.Section7SisterFibreFromModel
open Submission.Section7SisterFibreRankTwo
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterReductionSurjective
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterSubgroupFiniteIndex
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleProfiniteBase

noncomputable section

/-- The remaining monodromy theorem only for subgroups of free rank two.
This proposition is an explicit unproved input. -/
def SisterRankTwoInvariantSubgroupFiniteIndex : Prop :=
  ∀ U : Subgroup FibreGroup, Nonempty (U ≃* FibreGroup) →
    ∀ d : ℕ, 0 < d → ∀ g : FibreGroup,
      U.map (MulAut.conj g * sisterMonodromyAut ^ d).toMonoidHom = U →
      U.FiniteIndex

/-- The represented image has finite index once the rank-two dynamical
case is supplied. No compact-core assumption occurs. -/
theorem representationRange_finiteIndex_of_rankTwoInvariant
    (hinvariant : SisterRankTwoInvariantSubgroupFiniteIndex)
    {Lambda : Type} [Group Lambda] [Group.FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    rho.range.FiniteIndex := by
  let K := cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  obtain ⟨_hfg, _hnoncyclic, d, hd, g, hmap⟩ :=
    representedSisterIntersection_fibre_finite_invariant_data e rho hinfinite hlow
  have hrank := representedSisterIntersection_fibre_rankTwo e rho hinfinite hlow hselect
  let : (fibreIntersection K).FiniteIndex :=
    hinvariant (fibreIntersection K) hrank d hd g hmap
  have hdegree := nonzeroDegree_of_not_twoHomology K
    (representedSisterIntersection_not_isMulCommutative e rho hinfinite hlow)
    (representedSisterIntersection_not_twoHomology e rho hlow)
  let : K.FiniteIndex := finiteIndex_of_fibre_finiteIndex K hdegree
  refine ⟨fun hzero => ?_⟩
  exact Subgroup.FiniteIndex.index_ne_zero (H := K)
    (cyclicCoverModelIntersection_index_eq_zero rho.range hzero)

/-- The finite-index relative sister assembly, after the image index has
been proved by an independent argument. -/
theorem nonempty_bianchi_mulEquiv_of_rankTwoInvariant
    (hinvariant : SisterRankTwoInvariantSubgroupFiniteIndex)
    {Lambda : Type} [Group Lambda] [Group.FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    Nonempty (PSL3 ≃* Lambda) := by
  let : Group.FG PSL3 := Submission.bianchiGroup_fg
  let : rho.range.FiniteIndex :=
    representationRange_finiteIndex_of_rankTwoInvariant hinvariant e rho hinfinite hlow hselect
  have hmodel := (correspondingSisterModelInput_of_intersection_dichotomy
    hlow hselect) Lambda e rho hinfinite
  have hfibre := sisterIntersectionContainsFibre_of_model
    e rho sisterHolonomyCyclicCoverEquiv hmodel
  let K : Subgroup rho.range := sisterSubgroup.subgroupOf rho.range
  let H : Subgroup PSL3 := correspondingFiniteIndexSubgroup e rho K
  have hSourceIndex : H.index = sisterSubgroup.index :=
    (index_eq_twelve_of_hasModel12FCosetAction H hmodel).trans
      sisterSubgroup_index_eq_twelve.symm
  let eSource : profiniteCompletion H ≃ₜ* profiniteCompletion (CyclicCoverGroup 1) :=
    correspondingSisterCompletionEquivOfModel12F e rho hmodel sisterHolonomyCyclicCoverEquiv
  have hrange : rho.range = ⊤ :=
    range_eq_top_of_sister_correspondence_of_fibre e rho sisterSubgroup inferInstance
      sisterHolonomyCyclicCoverEquiv eSource hSourceIndex hfibre
  exact nonempty_mulEquiv_of_surjective_of_continuous_completion_equiv
    e.toMulEquiv e.continuous_toFun rho (MonoidHom.range_eq_top.mp hrange)

/-- Exact frozen target from continuity, arithmetic representation, the
checked finite certificates, and only the rank-two dynamical input. -/
theorem profinitelyRigid_bianchi_of_rankTwoInvariant
    (hcontinuous : CompletionEquivalenceContinuityInput)
    (hrep : InfiniteImageBianchiRepresentationInput)
    (hinvariant : SisterRankTwoInvariantSubgroupFiniteIndex)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    ProfinitelyRigid (BianchiGroup 3) := by
  let : Group.FG PSL3 := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg, Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  obtain ⟨rho, hinfinite⟩ := hrep Lambda e
  let ec := topologicalCompletionEquivOfContinuous e (hcontinuous Lambda e)
  exact nonempty_bianchi_mulEquiv_of_rankTwoInvariant hinvariant ec rho hinfinite hlow hselect

end
end Submission.Section7RankTwoInvariantAssembly
