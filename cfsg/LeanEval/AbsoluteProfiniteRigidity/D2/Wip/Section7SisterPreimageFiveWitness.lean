module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionEquivalenceFiveTransport
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFiniteIndex
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFibreContainingSubgroup

@[expose] public section

/-!
# Pulling the sister-bundle five-cover witness back to the literal preimage

This file contains the abstract integration layer for the Section 7
normal-index-five witness.  First, such a witness pulls back along any
surjective homomorphism.  Second, a fibre-containing finite-index sister
intersection is a cyclic cover, so a witness on every positive cyclic cover
pulls back to the literal sister preimage in the represented group.
-/

open Group

namespace Submission.Section7SisterPreimageFiveWitness

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionEquivalenceFiveTransport
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SisterFiniteIndex
open Submission.SisterBundleFibreContainingSubgroup
open Submission.SisterBundleMappingTorus

noncomputable section

/-- A normal index-five/mod-two-rank-five witness pulls back through a
surjective group homomorphism. -/
theorem normalIndexFiveModTwoRankFiveWitness_of_surjective
    {G H : Type} [Group G] [Group H] [Group.FG G]
    (f : G →* H) (hf : Function.Surjective f)
    (hH : NormalIndexFiveModTwoRankFiveWitness H) :
    NormalIndexFiveModTwoRankFiveWitness G := by
  obtain ⟨N, hNnormal, hNindex, hNmod⟩ := hH
  letI : N.Normal := hNnormal
  let K : Subgroup G := Subgroup.comap f N
  have hKnormal : K.Normal := by infer_instance
  have hKindex : K.index = 5 := by
    rw [show K.index = N.index by
      exact Subgroup.index_comap_of_surjective N hf]
    exact hNindex
  have hKindex0 : K.index ≠ 0 := by omega
  letI : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr hKindex0
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization K 2) :=
    modPowerAbelianization_finite K (by norm_num)
  let fK : K →* N :=
    (f.comp K.subtype).codRestrict N (fun x ↦ x.property)
  have hfK : Function.Surjective fK := by
    intro y
    obtain ⟨x, hx⟩ := hf (y : H)
    have hxK : x ∈ K := by
      change f x ∈ N
      rw [hx]
      exact y.property
    refine ⟨⟨x, hxK⟩, ?_⟩
    exact Subtype.ext hx
  let qN : N →* ModPowerAbelianization N 2 :=
    (QuotientGroup.mk'
      (powMonoidHom 2 : Abelianization N →*
        Abelianization N).range).comp Abelianization.of
  have hqN : Function.Surjective qN :=
    (QuotientGroup.mk'_surjective _).comp
      QuotientGroup.mk_surjective
  let qK : K →* ModPowerAbelianization N 2 := qN.comp fK
  have hqK : Function.Surjective qK := hqN.comp hfK
  have hqKAb : Function.Surjective (Abelianization.lift qK) := by
    intro y
    obtain ⟨x, hx⟩ := hqK y
    refine ⟨Abelianization.of x, ?_⟩
    simpa only [Abelianization.lift_apply_of] using hx
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (modPowerAbelianization_pow_eq_one N 2)
      (Abelianization.lift qK) hqKAb
  refine ⟨K, hKnormal, hKindex, ?_⟩
  exact hNmod.trans (Nat.card_le_card_of_surjective qbar hqbar)

/-- The restriction of a representation to the literal sister preimage,
with codomain the corresponding intersection inside the sister subgroup. -/
def sisterPreimageToIntersection
    {Lambda : Type} [Group Lambda] (rho : Lambda →* PSL3) :
    Subgroup.comap rho sisterSubgroup →*
      rho.range.subgroupOf sisterSubgroup where
  toFun x := ⟨⟨rho x.1, x.2⟩, ⟨x.1, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

/-- The restriction to the literal sister preimage is onto the sister
intersection. -/
theorem sisterPreimageToIntersection_surjective
    {Lambda : Type} [Group Lambda] (rho : Lambda →* PSL3) :
    Function.Surjective (sisterPreimageToIntersection rho) := by
  intro y
  obtain ⟨x, hx⟩ := y.2
  have hxS : rho x ∈ sisterSubgroup := by
    rw [hx]
    exact y.1.2
  refine ⟨⟨x, hxS⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hx

/-- Generic integration endpoint.  If every positive cyclic cover carries
the five-cover witness, then fibre containment and finite index of the
image-side sister intersection give that witness on the literal preimage. -/
theorem sisterPreimageNormalIndexFiveModTwoRankFiveWitness_of_cyclicCovers
    (hcyclic : ∀ d : ℕ, d ≠ 0 →
      NormalIndexFiveModTwoRankFiveWitness (CyclicCoverGroup d))
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (rho : Lambda →* PSL3)
    (eSister : sisterSubgroup ≃* CyclicCoverGroup 1)
    [hJfinite : (rho.range.subgroupOf sisterSubgroup).FiniteIndex]
    (hfibre : SemidirectProduct.inl.range ≤
      Subgroup.map eSister.toMonoidHom
        (rho.range.subgroupOf sisterSubgroup)) :
    NormalIndexFiveModTwoRankFiveWitness
      (Subgroup.comap rho sisterSubgroup) := by
  let Delta : Subgroup Lambda := Subgroup.comap rho sisterSubgroup
  let J : Subgroup sisterSubgroup := rho.range.subgroupOf sisterSubgroup
  let J' : Subgroup (CyclicCoverGroup 1) :=
    Subgroup.map eSister.toMonoidHom J
  have hDeltaIndex0 : Delta.index ≠ 0 := by
    change (Subgroup.comap rho sisterSubgroup).index ≠ 0
    rw [Subgroup.index_comap]
    letI : sisterSubgroup.IsFiniteRelIndex rho.range :=
      Subgroup.isFiniteRelIndex_of_finiteIndex
    exact Subgroup.relIndex_ne_zero
  letI : Delta.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr hDeltaIndex0
  letI : Group.FG Delta := Subgroup.fg_of_index_ne_zero Delta
  have hJ'index0 : J'.index ≠ 0 := by
    change (Subgroup.map eSister.toMonoidHom J).index ≠ 0
    rw [Subgroup.index_map_of_bijective eSister.bijective J]
    exact Subgroup.FiniteIndex.index_ne_zero
  letI : J'.FiniteIndex := Subgroup.finiteIndex_iff.mpr hJ'index0
  obtain ⟨d, hd, _hindex, ⟨eJ'⟩⟩ :=
    exists_cyclicCover_mulEquiv_of_fibre_range_le_of_finiteIndex
      J' hfibre inferInstance
  let fDelta : Delta →* CyclicCoverGroup d :=
    eJ'.toMonoidHom.comp
      ((eSister.subgroupMap J).toMonoidHom.comp
        (sisterPreimageToIntersection rho))
  have hfDelta : Function.Surjective fDelta :=
    eJ'.surjective.comp
      ((eSister.subgroupMap J).surjective.comp
        (sisterPreimageToIntersection_surjective rho))
  exact normalIndexFiveModTwoRankFiveWitness_of_surjective
    fDelta hfDelta (hcyclic d hd)

end

end Submission.Section7SisterPreimageFiveWitness
