module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeFiniteIndexSafe
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeSisterModelTransport
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFullImageRankFive
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterIntersectionRightHomSplit
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterPreimageFiveWitness
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFibreFromModel

@[expose] public section

/-!
# The corresponding sister model from the intersection dichotomy

The low-index mod-power table rules out two homology directions on the
literal sister intersection of a completion-corresponding representation
image.  The zero mapping-torus-degree case has two such directions, so the
degree is nonzero.  The full/proper reduction dichotomy then leaves its
normal index-five/mod-two rank-five branch, which transports directly to
the corresponding source and selects the distinguished sister model.
-/

open Group

namespace Submission.Section7CorrespondingSisterModelFromDichotomy

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open AbsoluteProfiniteRigidity.BianchiRigidityAssembly
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.FiniteIndexCompletionEquivalenceFiveTransport
open Submission.Section7FreeHomology
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7RelativeFiniteIndexSafe
open Submission.Section7RelativeSisterModelAssembly
open Submission.Section7RelativeSisterModelTransport
open Submission.Section7SisterConcreteGenerators
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterFullImageRankFive
open Submission.Section7SisterHolonomyFaithful
open Submission.Section7SisterIntersectionCompactCore
open Submission.Section7SisterIntersectionAlgebraicReduction
open Submission.Section7SisterIntersectionFibreReduction
open Submission.Section7SisterIntersectionRightHomSplit
open Submission.Section7SisterPreimageFiveWitness
open Submission.Section7SisterFibreFromModel
open Submission.Section7SubgroupObstruction
open Submission.SisterBundleMappingTorus

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- A represented image of a group with the same profinite completion as
the Bianchi group has one of the two exceptional abelianizations. -/
theorem representationRange_exceptional_abelianization
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3) :
    Subsingleton (Abelianization rho.range) ∨
      Nat.card (Abelianization rho.range) = 3 := by
  rcases subsingleton_or_nontrivial (Abelianization rho.range) with
    hsub | hnontrivial
  · exact Or.inl hsub
  · letI : Nontrivial (Abelianization rho.range) := hnontrivial
    by_cases hcard : Nat.card (Abelianization rho.range) = 3
    · exact Or.inr hcard
    · obtain ⟨Q, ⟨q, hq⟩, hnew⟩ :=
        hasNewFiniteQuotient_of_nonexceptional_abelianization
          rho.range hcard
      let qLambda : Lambda →* Q := q.comp rho.rangeRestrict
      have hqLambda : Function.Surjective qLambda :=
        hq.comp (MonoidHom.rangeRestrict_surjective rho)
      obtain ⟨r, hr⟩ :=
        finite_surjection_of_continuous_completion_surjection
          e.toMonoidHom e.continuous_toFun e.surjective
          qLambda hqLambda
      exact (hnew r hr).elim

/-- The literal sister intersection has relative index at most twelve in
every subgroup of the Bianchi group. -/
theorem sisterIntersection_index_le_twelve (L : Subgroup PSL3) :
    (sisterSubgroup.subgroupOf L).index ≤ 12 := by
  calc
    (sisterSubgroup.subgroupOf L).index =
        sisterSubgroup.relIndex L := rfl
    _ ≤ sisterSubgroup.index := by
      have htop0 : sisterSubgroup.relIndex
          (⊤ : Subgroup PSL3) ≠ 0 := by
        simpa only [Subgroup.relIndex_top_right] using
          sisterSubgroup_index_ne_zero
      simpa only [Subgroup.relIndex_top_right] using
        (Subgroup.relIndex_le_of_le_right
          (show L ≤ (⊤ : Subgroup PSL3) from le_top) htop0)
    _ ≤ 12 := sisterSubgroup_index_le_twelve

/-- If the transported sister intersection has zero mapping-torus degree,
its freeness and the exceptional ambient abelianization force two homology
directions on the literal intersection inside `L`. -/
theorem sisterIntersection_hasTwo_of_zeroDegree
    (L : Subgroup PSL3) (hinfinite : Infinite L)
    (hexceptional : Subsingleton (Abelianization L) ∨
      Nat.card (Abelianization L) = 3)
    (hdegree :
      let K := cyclicCoverModelIntersection
        cyclicCoverToHolonomy_bijective L
      K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    HasTwoIntegralHomologyDirections
      (sisterSubgroup.subgroupOf L) := by
  let H : Subgroup L := sisterSubgroup.subgroupOf L
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective L
  let J : Subgroup sisterSubgroup := L.subgroupOf sisterSubgroup
  let eHJ : H ≃* J := subgroupOfSwapMulEquiv L sisterSubgroup
  let eJK : J ≃* K :=
    (cyclicCoverHolonomyMulEquiv
      cyclicCoverToHolonomy_bijective).symm.subgroupMap J
  let eHK : H ≃* K := eHJ.trans eJK
  have hnotcyclic : ¬ IsCyclic K :=
    cyclicCoverModelIntersection_not_isCyclic_of_exceptional
      L hinfinite hexceptional
  have hfree : IsFreeGroup K :=
    isFreeGroup_of_le_fibreKernel K hdegree
  letI : IsFreeGroup K := hfree
  have hnotcomm : ¬ IsMulCommutative K := by
    intro hcomm
    exact hnotcyclic
      (isCyclic_of_isFreeGroup_of_mul_commutative K hcomm)
  have htwoK : HasTwoIntegralHomologyDirections K :=
    hasTwoIntegralHomologyDirections_of_le_rightHom_ker_of_not_comm
      K hdegree hnotcomm
  exact hasTwoIntegralHomologyDirections_of_mulEquiv eHK.symm htwoK

/-- The literal sister preimage in the represented group carries the
normal-five witness.  The two-homology alternatives are impossible by the
checked low-index table, both at zero degree and in the proper/full image
dichotomy. -/
theorem sisterPreimageNormalIndexFiveModTwoRankFiveWitness_of_dichotomy
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    NormalIndexFiveModTwoRankFiveWitness
      (Subgroup.comap rho sisterSubgroup) := by
  let H : Subgroup rho.range :=
    sisterSubgroup.subgroupOf rho.range
  let K : Subgroup (CyclicCoverGroup 1) :=
    cyclicCoverModelIntersection cyclicCoverToHolonomy_bijective rho.range
  letI : H.FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf sisterSubgroup rho.range
  have hnotTwo : ¬ HasTwoIntegralHomologyDirections H :=
    not_hasTwoIntegralHomologyDirections_of_index_le_twelve
      e rho hlow H
        (sisterIntersection_index_le_twelve rho.range)
  have hexceptional :
      Subsingleton (Abelianization rho.range) ∨
        Nat.card (Abelianization rho.range) = 3 :=
    representationRange_exceptional_abelianization e rho
  have hdegree :
      ¬ K ≤ (SemidirectProduct.rightHom :
        CyclicCoverGroup 1 →* Multiplicative ℤ).ker := by
    intro hzero
    exact hnotTwo
      (sisterIntersection_hasTwo_of_zeroDegree
        rho.range hinfinite hexceptional hzero)
  have hdichotomy :=
    hasTwo_or_normalIndexFiveModTwoRankFiveWitness_of_nonzeroDegree
      rho.range inferInstance hexceptional hdegree
  have hwitnessH : NormalIndexFiveModTwoRankFiveWitness H := by
    rcases hdichotomy with htwo | hwitness
    · exact (hnotTwo htwo).elim
    · exact hwitness
  let Delta : Subgroup Lambda := Subgroup.comap rho sisterSubgroup
  have hDeltaIndex0 : Delta.index ≠ 0 := by
    change (Subgroup.comap rho sisterSubgroup).index ≠ 0
    rw [Subgroup.index_comap]
    letI : sisterSubgroup.IsFiniteRelIndex rho.range :=
      Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Subgroup.relIndex_ne_zero
  letI : Delta.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr hDeltaIndex0
  letI : Group.FG Delta := Subgroup.fg_of_index_ne_zero Delta
  let eHJ : H ≃* rho.range.subgroupOf sisterSubgroup :=
    subgroupOfSwapMulEquiv rho.range sisterSubgroup
  let p : Delta →* H :=
    eHJ.symm.toMonoidHom.comp (sisterPreimageToIntersection rho)
  have hp : Function.Surjective p :=
    eHJ.symm.surjective.comp
      (sisterPreimageToIntersection_surjective rho)
  exact normalIndexFiveModTwoRankFiveWitness_of_surjective
    p hp hwitnessH

/-- The full/proper projective-image dichotomy and the checked selector
discharge the complete corresponding-source sister-model input. -/
theorem correspondingSisterModelInput_of_intersection_dichotomy :
    AmbientLowIndexModPowerBound PSL3 12 →
      NormalIndexFiveModTwoRankFiveSelectsModel12F →
      CorrespondingSisterModelInput := by
  intro hlow hselect
  apply correspondingSisterModelInput_of_preimageNormalFiveWitness
    hselect
  intro Lambda _ _ _ e rho hinfinite
  exact
    sisterPreimageNormalIndexFiveModTwoRankFiveWitness_of_dichotomy
      e rho hinfinite hlow

/-- The fixed faithful sister holonomy, oriented toward its degree-one
free-by-cyclic model. -/
def sisterHolonomyCyclicCoverEquiv :
    sisterSubgroup ≃* CyclicCoverGroup 1 :=
  (MulEquiv.ofBijective cyclicCoverToHolonomy
    cyclicCoverToHolonomy_bijective).symm

/-- Once compact-core homology makes the represented image finite-index,
the model selected by the dichotomy forces the literal image-side sister
intersection to contain the entire free fibre. -/
theorem sisterIntersectionContainsFibreInput_of_intersection_dichotomy
    (hcore : InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    SisterIntersectionContainsFibreInput
      sisterHolonomyCyclicCoverEquiv := by
  intro Lambda _ _ _ e rho hinfinite
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hrangeIndex : rho.range.index ≠ 0 :=
    representationRange_index_ne_zero_of_compactCore
      e rho hinfinite hcore hlow
  letI : rho.range.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr hrangeIndex
  have hmodel : HasModel12FCosetAction
      (correspondingFiniteIndexSubgroup e rho
        (sisterSubgroup.subgroupOf rho.range)) :=
    (correspondingSisterModelInput_of_intersection_dichotomy
      hlow hselect) Lambda e rho hinfinite
  exact sisterIntersectionContainsFibre_of_model
    e rho sisterHolonomyCyclicCoverEquiv hmodel

/-- The dichotomy-selected model supplies its own fibre containment and
therefore closes the safe relative sister-model assembly. -/
theorem profinitelyRigid_bianchi_of_continuity_of_intersection_dichotomy
    (hcontinuous : CompletionEquivalenceContinuityInput)
    (hrep : InfiniteImageBianchiRepresentationInput)
    (hcore : InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F) :
    ProfinitelyRigid PSL3 :=
  profinitelyRigid_bianchi_of_continuity_of_sisterModel
    hcontinuous hrep hcore hlow sisterHolonomyCyclicCoverEquiv
    (correspondingSisterModelInput_of_intersection_dichotomy hlow hselect)
    (sisterIntersectionContainsFibreInput_of_intersection_dichotomy
      hcore hlow hselect)

end

end Submission.Section7CorrespondingSisterModelFromDichotomy
