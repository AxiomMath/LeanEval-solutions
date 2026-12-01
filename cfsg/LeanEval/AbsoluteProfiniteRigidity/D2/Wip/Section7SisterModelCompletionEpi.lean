module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeSisterCollapse
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterCompletionEquivalence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionFibreReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionEpimorphism
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleSquareClosure

@[expose] public section

/-!
# The unconditional completion epimorphism supplied by the sister model

Selecting the completion-corresponding source subgroup as `model12F`
identifies its profinite completion with that of the degree-one sister
bundle.  The finite-index correspondence map then gives a continuous
epimorphism onto the completion of the literal image-side sister
intersection.  Importantly, the latter intersection is not assumed to have
finite index in the sister bundle here.
-/

open Group

namespace Submission.Section7SisterModelCompletionEpi

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeSisterCollapse
open Submission.Section7SisterCompletionEquivalence
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleIndexTwoCompletionEpimorphism
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower
open Submission.SisterBundleSquareClosure

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- The selected `model12F` source supplies a continuous completion
epimorphism onto the transported literal sister intersection.  No
finite-index hypothesis on that target intersection is used. -/
theorem exists_continuous_surjective_completionModelIntersectionMap
    {Lambda : Type} [Group Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3)
    (hmodel : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range))) :
    ∃ P : Completion (CyclicCoverGroup 1) →*
        Completion
          (cyclicCoverModelIntersection
            cyclicCoverToHolonomy_bijective rho.range),
      Continuous P ∧ Function.Surjective P := by
  let K : Subgroup rho.range :=
    sisterSubgroup.subgroupOf rho.range
  let J : Subgroup sisterSubgroup :=
    rho.range.subgroupOf sisterSubgroup
  let eSister : sisterSubgroup ≃* CyclicCoverGroup 1 :=
    (cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm
  let J' : Subgroup (CyclicCoverGroup 1) :=
    Subgroup.map eSister.toMonoidHom J
  let H : Subgroup PSL3 :=
    correspondingFiniteIndexSubgroup e rho K
  let : K.FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf sisterSubgroup rho.range
  let eSource : Completion H ≃ₜ* Completion (CyclicCoverGroup 1) :=
    correspondingSisterCompletionEquivOfModel12F
      e rho hmodel eSister
  let eTarget : K ≃* J' :=
    (subgroupOfSwapEquiv sisterSubgroup rho.range).trans
      (eSister.subgroupMap J)
  let ETarget : Completion K ≃ₜ* Completion J' :=
    completionContinuousMulEquivOfMulEquiv eTarget
  let P₀ : Completion H →* Completion J' :=
    ETarget.toMonoidHom.comp (correspondingCompletionMap e rho K)
  let P : Completion (CyclicCoverGroup 1) →* Completion J' :=
    P₀.comp eSource.symm.toMonoidHom
  have hPcontinuous : Continuous P :=
    ETarget.continuous_toFun.comp
      ((correspondingCompletionMap_continuous e rho K).comp
        eSource.symm.continuous_toFun)
  have hPsurjective : Function.Surjective P :=
    ETarget.surjective.comp
      ((correspondingCompletionMap_surjective e rho K).comp
        eSource.symm.surjective)
  exact ⟨P, hPcontinuous, hPsurjective⟩

/-- Consequently, the mod-two abelianization of the transported sister
intersection has at most two elements.  This is the strongest direct
finite-quotient consequence needed from the model completion epimorphism. -/
theorem cyclicCoverModelIntersection_modPower_two_natCard_le_of_model
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3)
    (hmodel : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range))) :
    Nat.card
        (ModPowerAbelianization
          (cyclicCoverModelIntersection
            cyclicCoverToHolonomy_bijective rho.range) 2) ≤ 2 := by
  let J : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection
      cyclicCoverToHolonomy_bijective rho.range
  let : Group.FG J :=
    cyclicCoverModelIntersection_fg rho.range inferInstance
  let : Finite (TorsionQuotient 1) := torsionQuotient_one_finite
  let : Finite
      (ModPowerAbelianization (CyclicCoverGroup 1) 2) :=
    cyclicCoverModPower_finite 1 (by norm_num)
  let : Finite (ModPowerAbelianization J 2) :=
    modPowerAbelianization_finite J (by norm_num)
  obtain ⟨P, hPcontinuous, hPsurjective⟩ :=
    exists_continuous_surjective_completionModelIntersectionMap
      e rho hmodel
  have hle : Nat.card (ModPowerAbelianization J 2) ≤
      Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) 2) :=
    modPowerAbelianization_card_le_of_continuous_completionEpi
      P hPcontinuous hPsurjective
  simpa only [cyclicCover_one_modPower_two_natCard] using hle

end

end Submission.Section7SisterModelCompletionEpi
