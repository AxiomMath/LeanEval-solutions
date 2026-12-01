module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiContinuityAssembly
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeFiniteIndexSafe
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeSisterCollapse
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCompletionEquivalence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterReductionSurjective

@[expose] public section

/-!
# Relative Section 7 assembly from the sister coset model

This evaluator-safe assembly joins the automatic-continuity interface to
the finite-index correspondence, the `model12F` selector endpoint, and the
sister-bundle collapse.  The expensive finite classifications remain
explicit propositions and are not imported here.
-/

open Group

namespace Submission.Section7RelativeSisterModelAssembly

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open AbsoluteProfiniteRigidity.BianchiRigidityAssembly
open Submission.BianchiPresentationGenerators
open Submission.ContinuousProfiniteHopf
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeFiniteIndexSafe
open Submission.Section7RelativeSisterCollapse
open Submission.Section7SisterCompletionEquivalence
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterReductionSurjective
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The source-side output of the paper's normal index-five chain
enumeration, localized to the completion correspondent of the actual
image's sister intersection. -/
def CorrespondingSisterModelInput : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3), Infinite rho.range →
      HasModel12FCosetAction
        (correspondingFiniteIndexSubgroup e rho
          (sisterSubgroup.subgroupOf rho.range))

/-- The geometric image-side output needed by the collapse: after
identifying the fixed sister subgroup with its mapping-torus model, the
actual image intersection contains the whole free fibre. -/
def SisterIntersectionContainsFibreInput
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1) : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3), Infinite rho.range →
      SemidirectProduct.inl.range ≤
        Subgroup.map eSister.toMonoidHom
          (rho.range.subgroupOf sisterSubgroup)

/-- Carrying a `model12F` coset labelling forces the subgroup index to be
exactly twelve. -/
theorem index_eq_twelve_of_hasModel12FCosetAction
    (H : Subgroup PSL3) (hH : HasModel12FCosetAction H) :
    H.index = 12 := by
  rcases hH with ⟨eH, _⟩
  rw [H.index_eq_card]
  simpa using Nat.card_congr eH

/-- One-competitor form of the complete safe assembly. -/
theorem nonempty_bianchi_mulEquiv_of_sisterModel
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hcore : InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1)
    (hmodel : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range)))
    (hfibre : SemidirectProduct.inl.range ≤
      Subgroup.map eSister.toMonoidHom
        (rho.range.subgroupOf sisterSubgroup)) :
    Nonempty (PSL3 ≃* Lambda) := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hrangeIndex : rho.range.index ≠ 0 :=
    representationRange_index_ne_zero_of_compactCore
      e rho hinfinite hcore hlow
  letI : rho.range.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr hrangeIndex
  let K : Subgroup rho.range :=
    sisterSubgroup.subgroupOf rho.range
  let H : Subgroup PSL3 :=
    correspondingFiniteIndexSubgroup e rho K
  have hSourceIndex : H.index = sisterSubgroup.index :=
    (index_eq_twelve_of_hasModel12FCosetAction H hmodel).trans
      sisterSubgroup_index_eq_twelve.symm
  let eSource : profiniteCompletion H ≃ₜ*
      profiniteCompletion (CyclicCoverGroup 1) :=
    correspondingSisterCompletionEquivOfModel12F
      e rho hmodel eSister
  have hrange : rho.range = ⊤ :=
    range_eq_top_of_sister_correspondence_of_fibre
      e rho sisterSubgroup inferInstance eSister eSource
        hSourceIndex hfibre
  have hrho : Function.Surjective rho :=
    MonoidHom.range_eq_top.mp hrange
  exact nonempty_mulEquiv_of_surjective_of_continuous_completion_equiv
    e.toMulEquiv e.continuous_toFun rho hrho

/-- Strongest top-level theorem in the safe sister-model route.  It consumes
the automatic-continuity endpoint directly; the only remaining Section 7
inputs are the compact-core conclusion, the finite low-index mod-power
table, the corresponding-source `model12F` selection, and the fibre
containment statement. -/
theorem profinitelyRigid_bianchi_of_continuity_of_sisterModel
    (hcontinuous : CompletionEquivalenceContinuityInput)
    (hrep : InfiniteImageBianchiRepresentationInput)
    (hcore : InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1)
    (hmodel : CorrespondingSisterModelInput)
    (hfibre : SisterIntersectionContainsFibreInput eSister) :
    ProfinitelyRigid PSL3 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  obtain ⟨rho, hinfinite⟩ := hrep Lambda e
  let ec : profiniteCompletion PSL3 ≃ₜ*
      profiniteCompletion Lambda :=
    topologicalCompletionEquivOfContinuous e (hcontinuous Lambda e)
  exact nonempty_bianchi_mulEquiv_of_sisterModel
    ec rho hinfinite hcore hlow eSister
      (hmodel Lambda ec rho hinfinite)
      (hfibre Lambda ec rho hinfinite)

end

end Submission.Section7RelativeSisterModelAssembly
