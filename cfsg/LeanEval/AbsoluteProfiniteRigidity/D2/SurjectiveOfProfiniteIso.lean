module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RankTwoInvariantAssembly
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterRankTwoInvariantInput
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexBridge
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7NormalFiveModelSelector
public import LeanEval.AbsoluteProfiniteRigidity.Basic

/-! # D2 glue: the ported WIP proves `ρ.range = ⊤` for a representation
`ρ : Δ → Γ` with infinite image and `Δ̂ ≅ Γ̂`. -/

@[expose] public section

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
open Submission.Section7RankTwoInvariantAssembly

noncomputable section

theorem wip_range_eq_top (Δ : Type) [Group Δ] [Group.FG Δ] [Group.ResiduallyFinite Δ]
    (e : AbsoluteProfiniteRigidity.profiniteCompletion Δ ≃ₜ*
      AbsoluteProfiniteRigidity.profiniteCompletion (AbsoluteProfiniteRigidity.BianchiGroup 3))
    (ρ : Δ →* AbsoluteProfiniteRigidity.BianchiGroup 3) (hinf : Infinite ρ.range) :
    ρ.range = ⊤ := by
  let e' := e.symm
  have hinvariant := Submission.SisterRankTwoInvariantInput.sisterRankTwoInvariantSubgroupFiniteIndex
  have hlow := Submission.Section7LowIndexBridge.ambientLowIndexModPowerBound_twelve
  have hselect := Submission.Section7NormalFiveModelSelector.normalIndexFiveModTwoRankFiveSelectsModel12F
  let : Group.FG PSL3 := Submission.bianchiGroup_fg
  let : ρ.range.FiniteIndex :=
    representationRange_finiteIndex_of_rankTwoInvariant hinvariant e' ρ hinf hlow hselect
  have hmodel := (correspondingSisterModelInput_of_intersection_dichotomy
    hlow hselect) Δ e' ρ hinf
  have hfibre := sisterIntersectionContainsFibre_of_model
    e' ρ sisterHolonomyCyclicCoverEquiv hmodel
  let K : Subgroup ρ.range := sisterSubgroup.subgroupOf ρ.range
  let H : Subgroup PSL3 := correspondingFiniteIndexSubgroup e' ρ K
  have hSourceIndex : H.index = sisterSubgroup.index :=
    (index_eq_twelve_of_hasModel12FCosetAction H hmodel).trans
      sisterSubgroup_index_eq_twelve.symm
  let eSource : profiniteCompletion H ≃ₜ* profiniteCompletion (CyclicCoverGroup 1) :=
    correspondingSisterCompletionEquivOfModel12F e' ρ hmodel sisterHolonomyCyclicCoverEquiv
  exact range_eq_top_of_sister_correspondence_of_fibre e' ρ sisterSubgroup inferInstance
      sisterHolonomyCyclicCoverEquiv eSource hSourceIndex hfibre

end
