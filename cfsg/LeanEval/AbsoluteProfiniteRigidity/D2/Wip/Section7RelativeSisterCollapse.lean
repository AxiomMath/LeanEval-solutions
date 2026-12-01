module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFibreContainingSubgroup
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionEpimorphism

@[expose] public section

/-!
# The relative sister-bundle collapse

This file assembles the final algebraic part of the finite-index argument in
Section 7.  Once the subgroup selected by completion correspondence is the
degree-one sister bundle and the literal intersection on the image side
contains the free fibre, the image cannot be proper.  A proper intersection
would be a cyclic cover of degree at least two, contradicting the checked
completion-epimorphism obstruction.
-/

open Group

namespace Submission.Section7RelativeSisterCollapse

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.SisterBundleFibreContainingSubgroup
open Submission.SisterBundleIndexTwoCompletionEpimorphism
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The two incarnations of an intersection, as a subgroup of either
factor, are canonically isomorphic. -/
def subgroupOfSwapEquiv {G : Type*} [Group G]
    (H K : Subgroup G) : H.subgroupOf K ≃* K.subgroupOf H where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The finite-index image collapses to the whole ambient group after the
two genuinely geometric/enumerative facts have been supplied: the source
correspondent has the sister subgroup's profinite completion (including its
ambient index), and the
image-side sister intersection contains the full free fibre. -/
theorem range_eq_top_of_sister_correspondence_of_fibre
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion PSL3 ≃ₜ* profiniteCompletion Lambda)
    (rho : Lambda →* PSL3) [rho.range.FiniteIndex]
    (S : Subgroup PSL3) (hSfinite : S.FiniteIndex)
    (eS : S ≃* CyclicCoverGroup 1)
    (eSource : profiniteCompletion (correspondingFiniteIndexSubgroup e rho
        (S.subgroupOf rho.range)) ≃ₜ*
      profiniteCompletion (CyclicCoverGroup 1))
    (hSourceIndex :
      (correspondingFiniteIndexSubgroup e rho
        (S.subgroupOf rho.range)).index = S.index)
    (hfibre : SemidirectProduct.inl.range ≤
      Subgroup.map eS.toMonoidHom (rho.range.subgroupOf S)) :
    rho.range = ⊤ := by
  haveI : S.FiniteIndex := hSfinite
  let K : Subgroup rho.range := S.subgroupOf rho.range
  let J : Subgroup S := rho.range.subgroupOf S
  let J' : Subgroup (CyclicCoverGroup 1) :=
    Subgroup.map eS.toMonoidHom J
  have hJindex : J.index ≠ 0 := by
    exact Subgroup.FiniteIndex.index_ne_zero
  have hJ'index : J'.index ≠ 0 := by
    change (Subgroup.map eS.toMonoidHom J).index ≠ 0
    rw [Subgroup.index_map_of_bijective eS.bijective J]
    exact hJindex
  haveI : J'.FiniteIndex := Subgroup.finiteIndex_iff.mpr hJ'index
  by_cases hJ'top : J' = ⊤
  · have hSle : S ≤ rho.range := by
      intro g hg
      let gS : S := ⟨g, hg⟩
      have heg : eS gS ∈ J' := by
        rw [hJ'top]
        exact Subgroup.mem_top (eS gS)
      rcases heg with ⟨j, hj, hjeq⟩
      have hjg : (j : PSL3) = g := by
        exact congrArg Subtype.val (eS.injective hjeq)
      change (j : PSL3) ∈ rho.range at hj
      rwa [hjg] at hj
    have hKindex : K.index = S.index := by
      calc
        K.index =
            (correspondingFiniteIndexSubgroup e rho K).index :=
          (correspondingFiniteIndexSubgroup_index e rho K).symm
        _ = S.index := hSourceIndex
    have hrel : S.relIndex rho.range = S.index := by
      exact hKindex
    have hmul := Subgroup.relIndex_mul_index hSle
    rw [hrel] at hmul
    have hrangeIndex : rho.range.index = 1 := by
      apply Nat.mul_left_cancel (Nat.pos_of_ne_zero
        (Subgroup.FiniteIndex.index_ne_zero (H := S)))
      simpa using hmul
    exact Subgroup.index_eq_one.mp hrangeIndex
  · obtain ⟨d, hd, _hindex, ⟨eJ'⟩⟩ :=
      exists_cyclicCover_mulEquiv_of_fibre_range_le_of_finiteIndex_of_ne_top
        J' hfibre inferInstance hJ'top
    let eTarget : K ≃* CyclicCoverGroup d :=
      (subgroupOfSwapEquiv S rho.range).trans
        ((eS.subgroupMap J).trans eJ')
    exact (false_of_correspondingFiniteIndexSubgroups_of_sourceCompletionEquiv_degreeOne_degree_ge_two
      e rho K hd eSource eTarget).elim

end

end Submission.Section7RelativeSisterCollapse
