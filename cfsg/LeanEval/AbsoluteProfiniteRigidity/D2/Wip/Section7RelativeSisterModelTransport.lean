module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionEquivalenceFiveTransport
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7RelativeSisterModelAssembly
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterPullbackCompletion

@[expose] public section

/-!
# Transporting the Section 7 witness into the sister-model selector

This evaluator-safe wrapper separates the two remaining finite inputs: the
normal-index-five Proposition 7.3 selector and the construction of its
witness on the literal sister preimage.
-/

namespace Submission.Section7RelativeSisterModelTransport

open Group
open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.FiniteIndexCompletionEquivalenceFiveTransport
open Submission.Section7RelativeSisterModelAssembly
open Submission.Section7SisterCosetRelabelling
open Submission.Section7SisterFiniteIndex
open Submission.Section7SisterPullbackCompletion

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- Finite selector interface for Proposition 7.3. -/
def NormalIndexFiveModTwoRankFiveSelectsModel12F : Prop :=
  ∀ H : Subgroup PSL3, H.index ≠ 0 → H.index ≤ 12 →
    NormalIndexFiveModTwoRankFiveWitness H →
      HasModel12FCosetAction H

/-- The image-side witness input, stated on the literal sister preimage in
the represented group. -/
def SisterPreimageNormalIndexFiveModTwoRankFiveInput : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (_e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3), Infinite rho.range →
      NormalIndexFiveModTwoRankFiveWitness
        (Subgroup.comap rho sisterSubgroup)

/-- The pullback completion equivalence and the finite selector turn an
image-side normal index-five witness into the exact corresponding-source
model input consumed by the safe Section 7 assembly. -/
theorem correspondingSisterModelInput_of_preimageNormalFiveWitness
    (hselect : NormalIndexFiveModTwoRankFiveSelectsModel12F)
    (hwitness : SisterPreimageNormalIndexFiveModTwoRankFiveInput) :
    CorrespondingSisterModelInput := by
  intro Lambda _ _ _ e rho hinfinite
  let Delta : Subgroup Lambda := Subgroup.comap rho sisterSubgroup
  let K : Subgroup rho.range := sisterSubgroup.subgroupOf rho.range
  let H : Subgroup PSL3 := correspondingFiniteIndexSubgroup e rho K
  have hDeltaIndex0 : Delta.index ≠ 0 := by
    change (Subgroup.comap rho sisterSubgroup).index ≠ 0
    rw [Subgroup.index_comap]
    letI : sisterSubgroup.IsFiniteRelIndex rho.range :=
      Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Subgroup.relIndex_ne_zero
  letI : Delta.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr hDeltaIndex0
  letI : Group.FG Delta := Subgroup.fg_of_index_ne_zero Delta
  have hHindex0 : H.index ≠ 0 := by
    rw [show H.index = K.index by
      exact correspondingFiniteIndexSubgroup_index e rho K]
    exact Subgroup.FiniteIndex.index_ne_zero
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hHindex0
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  have hHindex : H.index ≤ 12 := by
    calc
      H.index = K.index := correspondingFiniteIndexSubgroup_index e rho K
      _ = sisterSubgroup.relIndex rho.range := rfl
      _ ≤ sisterSubgroup.index := by
        have htop0 : sisterSubgroup.relIndex
            (⊤ : Subgroup PSL3) ≠ 0 := by
          simpa only [Subgroup.relIndex_top_right] using
            sisterSubgroup_index_ne_zero
        simpa only [Subgroup.relIndex_top_right] using
          (Subgroup.relIndex_le_of_le_right
            (show rho.range ≤ (⊤ : Subgroup PSL3) from le_top)
            htop0)
      _ ≤ 12 := sisterSubgroup_index_le_twelve
  have hDelta : NormalIndexFiveModTwoRankFiveWitness Delta :=
    hwitness Lambda e rho hinfinite
  have hH : NormalIndexFiveModTwoRankFiveWitness H :=
    normalIndexFiveModTwoRankFiveWitness_of_completionEquiv
      (correspondingSisterCompletionEquivPreimage e rho) hDelta
  exact hselect H hHindex0 hHindex hH

end

end Submission.Section7RelativeSisterModelTransport
