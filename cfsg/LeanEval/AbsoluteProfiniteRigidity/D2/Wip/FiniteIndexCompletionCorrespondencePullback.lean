module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence

@[expose] public section

open CategoryTheory Group

/-!
# Pullbacks under finite-index completion correspondence

For a surjective homomorphism, the completion range of the preimage of a
finite-index subgroup is exactly the pullback of that subgroup's completion
range.  Consequently the source subgroup selected by completion
correspondence has completion equivalent to the full discrete preimage, not
merely a completion epimorphism onto the subgroup of the representation
range.
-/

namespace Submission.FiniteIndexCompletionCorrespondencePullback

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.FiniteIndexCompletionCorrespondence
open Submission.SisterBundleFiniteIndexCompletion

universe u

noncomputable section

abbrev Completion (G : Type u) [Group G] := profiniteCompletion G

/-- Completion ranges commute with pullback along a surjective discrete
homomorphism. -/
theorem completionFiniteIndexSubgroupRange_comap_completionMap
    {G A : Type u} [Group G] [Group A]
    (f : G →* A) (hf : Function.Surjective f)
    (K : Subgroup A) [K.FiniteIndex] :
    Subgroup.comap (completionMap f).hom.toMonoidHom
        (completionFiniteIndexSubgroupRange K) =
      completionFiniteIndexSubgroupRange (Subgroup.comap f K) := by
  let P : Subgroup G := Subgroup.comap f K
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let etaA : A →* Completion A :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk A)).hom
  let F : Completion G →* Completion A :=
    (completionMap f).hom.toMonoidHom
  let U : Subgroup (Completion G) :=
    Subgroup.comap F (completionFiniteIndexSubgroupRange K)
  let V : Subgroup (Completion G) := completionFiniteIndexSubgroupRange P
  letI : P.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective K hf]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hUopen : IsOpen (U : Set (Completion G)) := by
    exact (completionFiniteIndexSubgroupRange_isOpen K).preimage
      (completionMap f).hom.continuous_toFun
  have hVopen : IsOpen (V : Set (Completion G)) :=
    completionFiniteIndexSubgroupRange_isOpen P
  have hUcomap : Subgroup.comap etaG U = P := by
    ext g
    change F (etaG g) ∈ completionFiniteIndexSubgroupRange K ↔ f g ∈ K
    rw [show F (etaG g) = etaA (f g) by
      exact completionMap_eta f g]
    rw [← SetLike.mem_coe, ← SetLike.mem_coe]
    change f g ∈ Subgroup.comap etaA
      (completionFiniteIndexSubgroupRange K) ↔ f g ∈ K
    rw [completionFiniteIndexSubgroupRange_comap_eta K]
  have hVcomap : Subgroup.comap etaG V = P :=
    completionFiniteIndexSubgroupRange_comap_eta P
  change U = V
  apply le_antisymm
  · apply openSubgroup_le_of_comap_eta_le G hUopen
      (Subgroup.isClosed_of_isOpen V hVopen)
    rw [hUcomap, hVcomap]
  · apply openSubgroup_le_of_comap_eta_le G hVopen
      (Subgroup.isClosed_of_isOpen U hUopen)
    rw [hVcomap, hUcomap]

/-- Pulling back the intersection with the representation range is the same
as pulling back the ambient subgroup directly. -/
theorem comap_rangeRestrict_subgroupOf
    {Lambda A : Type u} [Group Lambda] [Group A]
    (rho : Lambda →* A) (S : Subgroup A) :
    Subgroup.comap rho.rangeRestrict (S.subgroupOf rho.range) =
      Subgroup.comap rho S := by
  rfl

/-- The strongest pullback form of finite-index correspondence: the
corresponding source subgroup has profinite completion equivalent to the
full discrete preimage of the target subgroup. -/
noncomputable def correspondingCompletionEquivPreimage
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ*
      Completion (Subgroup.comap rho.rangeRestrict K) := by
  let P : Subgroup Lambda := Subgroup.comap rho.rangeRestrict K
  letI : P.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,
      Subgroup.index_comap_of_surjective K
        (MonoidHom.rangeRestrict_surjective rho)]
    exact Subgroup.FiniteIndex.index_ne_zero
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let V : Subgroup (Completion Lambda) :=
    completionFiniteIndexSubgroupRange P
  let U : Subgroup (Completion G) := Subgroup.comap e.toMonoidHom V
  have hVopen : IsOpen (V : Set (Completion Lambda)) :=
    completionFiniteIndexSubgroupRange_isOpen P
  have hUopen : IsOpen (U : Set (Completion G)) :=
    hVopen.preimage e.continuous_toFun
  have hpull :
      Subgroup.comap (completionRangeComposite e rho)
          (completionFiniteIndexSubgroupRange K) = U := by
    change Subgroup.comap
        ((completionMap rho.rangeRestrict).hom.toMonoidHom.comp
          e.toMonoidHom)
        (completionFiniteIndexSubgroupRange K) =
      Subgroup.comap e.toMonoidHom
        (completionFiniteIndexSubgroupRange P)
    rw [← Subgroup.comap_comap,
      completionFiniteIndexSubgroupRange_comap_completionMap
        rho.rangeRestrict (MonoidHom.rangeRestrict_surjective rho) K]
  have hcorresponding :
      correspondingFiniteIndexSubgroup e rho K =
        Subgroup.comap etaG U := by
    change Subgroup.comap etaG
        (Subgroup.comap (completionRangeComposite e rho)
          (completionFiniteIndexSubgroupRange K)) =
      Subgroup.comap etaG U
    rw [hpull]
  let Esource : Completion (Subgroup.comap etaG U) ≃ₜ* U :=
    completionComapOpenSubgroupEquiv G U hUopen
  let Eambient : U ≃ₜ* V :=
    { toMulEquiv :=
        { toFun := fun x ↦ ⟨e x, x.property⟩
          invFun := fun y ↦ ⟨e.symm y, by
            change e (e.symm y) ∈ V
            simpa using y.property⟩
          left_inv := fun x ↦ Subtype.ext (e.left_inv x)
          right_inv := fun y ↦ Subtype.ext (e.right_inv y)
          map_mul' := fun x y ↦ Subtype.ext (e.map_mul x y) }
      continuous_toFun :=
        (e.continuous_toFun.comp continuous_subtype_val).subtype_mk
          (fun x ↦ x.property)
      continuous_invFun :=
        (e.symm.continuous_toFun.comp continuous_subtype_val).subtype_mk
          (fun y ↦ by
            change e (e.symm y) ∈ V
            simpa using y.property) }
  let Etarget : Completion P ≃ₜ* V :=
    completionFiniteIndexSubgroupEquivRange P
  change Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ*
    Completion P
  rw [hcorresponding]
  exact Esource.trans (Eambient.trans Etarget.symm)

/-- Ambient-subgroup specialization used in Section 7: the source
correspondent of `S ∩ rho.range` has the same profinite completion as the
literal preimage of `S` in the represented group. -/
noncomputable def correspondingCompletionEquivComap
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (S : Subgroup A) [S.FiniteIndex] :
    Completion (correspondingFiniteIndexSubgroup e rho
        (S.subgroupOf rho.range)) ≃ₜ*
      Completion (Subgroup.comap rho S) := by
  rw [← comap_rangeRestrict_subgroupOf rho S]
  exact correspondingCompletionEquivPreimage e rho
    (S.subgroupOf rho.range)

end

end Submission.FiniteIndexCompletionCorrespondencePullback
