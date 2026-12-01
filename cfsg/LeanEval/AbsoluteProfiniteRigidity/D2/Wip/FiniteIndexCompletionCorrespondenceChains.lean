module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence

@[expose] public section

open CategoryTheory Group

/-!
# Chains under finite-index completion correspondence

Finite-index correspondence is monotone and preserves both relative index
and relative normality.  The normality argument uses density of the discrete
subgroup inside its open completion range and the fact that the normalizer of
an open subgroup is closed.
-/

namespace Submission.FiniteIndexCompletionCorrespondenceChains

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open AbsoluteProfiniteRigidity.SubgroupSeparability
open Submission.FiniteIndexCompletionCorrespondence

universe u

noncomputable section

theorem completionFiniteIndexSubgroupRange_mono
    {G : Type u} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    completionFiniteIndexSubgroupRange H ≤
      completionFiniteIndexSubgroupRange K := by
  let i : H →* K := Subgroup.inclusion hHK
  rintro _ ⟨x, rfl⟩
  refine ⟨(completionMap i).hom x, ?_⟩
  have hcomp := completionMap_comp i K.subtype
  have hx := ConcreteCategory.congr_hom hcomp x
  exact hx.symm

theorem correspondingFiniteIndexSubgroup_mono
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    {H K : Subgroup rho.range} (hHK : H ≤ K) :
    correspondingFiniteIndexSubgroup e rho H ≤
      correspondingFiniteIndexSubgroup e rho K := by
  apply Subgroup.comap_mono
  apply Subgroup.comap_mono
  exact completionFiniteIndexSubgroupRange_mono hHK

theorem completionFiniteIndexSubgroupRange_conj_mem
    {G : Type u} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    [H.FiniteIndex] [(H.subgroupOf K).Normal]
    (k : G) (hk : k ∈ K) (v : Completion G)
    (hv : v ∈ completionFiniteIndexSubgroupRange H) :
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom k * v *
        ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom k)⁻¹ ∈
      completionFiniteIndexSubgroupRange H := by
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let etaH : H →* Completion H :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk H)).hom
  let FH : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  obtain ⟨x, rfl⟩ := hv
  apply isClosed_property
    (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk H))
    ((completionFiniteIndexSubgroupRange_isClosed H).preimage
      ((continuous_const.mul
        (completionMap H.subtype).hom.continuous_toFun).mul
          continuous_const))
  intro h
  have hconj : k * (h : G) * k⁻¹ ∈ H :=
    (Subgroup.normal_subgroupOf_iff hHK).mp inferInstance
      (h : G) k h.property hk
  change etaG k * FH (etaH h) * (etaG k)⁻¹ ∈
    completionFiniteIndexSubgroupRange H
  have hcompat : FH (etaH h) = etaG (h : G) :=
    completionMap_eta H.subtype h
  rw [hcompat, ← map_inv, ← map_mul, ← map_mul]
  refine ⟨etaH ⟨k * (h : G) * k⁻¹, hconj⟩, ?_⟩
  exact completionMap_eta H.subtype ⟨k * (h : G) * k⁻¹, hconj⟩

theorem completionFiniteIndexSubgroupRange_normal_subgroupOf
    {G : Type u} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    [H.FiniteIndex] [K.FiniteIndex] [(H.subgroupOf K).Normal] :
    ((completionFiniteIndexSubgroupRange H).subgroupOf
      (completionFiniteIndexSubgroupRange K)).Normal := by
  have hle : completionFiniteIndexSubgroupRange H ≤
      completionFiniteIndexSubgroupRange K :=
    completionFiniteIndexSubgroupRange_mono hHK
  rw [Subgroup.normal_subgroupOf_iff hle]
  intro v k hv hk
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let N : Subgroup (Completion G) :=
    Subgroup.normalizer (completionFiniteIndexSubgroupRange H)
  have hNclosed : IsClosed (N : Set (Completion G)) := by
    have hHopen : IsOpen
        (completionFiniteIndexSubgroupRange H : Set (Completion G)) :=
      completionFiniteIndexSubgroupRange_isOpen H
    have hNopen : IsOpen (N : Set (Completion G)) :=
      Subgroup.isOpen_of_openSubgroup N
        (U := ⟨completionFiniteIndexSubgroupRange H, hHopen⟩)
        (Subgroup.le_normalizer)
    exact Subgroup.isClosed_of_isOpen N hNopen
  have hKleN : K ≤ Subgroup.comap etaG N := by
    intro g hg
    change etaG g ∈
      Subgroup.normalizer (completionFiniteIndexSubgroupRange H)
    rw [Subgroup.mem_normalizer_iff]
    intro w
    constructor
    · intro hw
      exact completionFiniteIndexSubgroupRange_conj_mem
        hHK (g : G) hg w hw
    · intro hw
      have hinv : (g : G)⁻¹ ∈ K := K.inv_mem hg
      have hc := completionFiniteIndexSubgroupRange_conj_mem
        hHK ((g : G)⁻¹) hinv (etaG g * w * (etaG g)⁻¹) hw
      change etaG (g⁻¹) * (etaG g * w * (etaG g)⁻¹) *
        (etaG (g⁻¹))⁻¹ ∈ completionFiniteIndexSubgroupRange H at hc
      rw [map_inv] at hc
      have heq : (etaG g)⁻¹ * (etaG g * w * (etaG g)⁻¹) *
          ((etaG g)⁻¹)⁻¹ = w := by
        group
      rwa [heq] at hc
  have hVleN : completionFiniteIndexSubgroupRange K ≤ N := by
    apply Submission.SisterBundleFiniteIndexCompletion.openSubgroup_le_of_comap_eta_le G
      (completionFiniteIndexSubgroupRange_isOpen K) hNclosed
    rw [completionFiniteIndexSubgroupRange_comap_eta K]
    exact hKleN
  exact (Subgroup.mem_normalizer_iff.mp (hVleN hk) v).mp hv

theorem correspondingFiniteIndexSubgroup_normal_subgroupOf
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    {H K : Subgroup rho.range} (hHK : H ≤ K)
    [H.FiniteIndex] [K.FiniteIndex] [(H.subgroupOf K).Normal] :
    ((correspondingFiniteIndexSubgroup e rho H).subgroupOf
      (correspondingFiniteIndexSubgroup e rho K)).Normal := by
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let F : Completion G →* Completion rho.range :=
    completionRangeComposite e rho
  have hsource : correspondingFiniteIndexSubgroup e rho H ≤
      correspondingFiniteIndexSubgroup e rho K :=
    correspondingFiniteIndexSubgroup_mono e rho hHK
  have htarget :
      ((completionFiniteIndexSubgroupRange H).subgroupOf
        (completionFiniteIndexSubgroupRange K)).Normal :=
    completionFiniteIndexSubgroupRange_normal_subgroupOf hHK
  rw [Subgroup.normal_subgroupOf_iff hsource]
  intro h k hh hk
  change F (etaG (k * h * k⁻¹)) ∈
    completionFiniteIndexSubgroupRange H
  change F (etaG h) ∈ completionFiniteIndexSubgroupRange H at hh
  change F (etaG k) ∈ completionFiniteIndexSubgroupRange K at hk
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
  exact (Subgroup.normal_subgroupOf_iff
    (completionFiniteIndexSubgroupRange_mono hHK)).mp htarget
      (F (etaG h)) (F (etaG k)) hh hk

theorem correspondingFiniteIndexSubgroup_relIndex
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    {H K : Subgroup rho.range} (hHK : H ≤ K)
    [H.FiniteIndex] [K.FiniteIndex] :
    (correspondingFiniteIndexSubgroup e rho H).relIndex
        (correspondingFiniteIndexSubgroup e rho K) =
      H.relIndex K := by
  have hsource : correspondingFiniteIndexSubgroup e rho H ≤
      correspondingFiniteIndexSubgroup e rho K :=
    correspondingFiniteIndexSubgroup_mono e rho hHK
  have hs := Subgroup.relIndex_mul_index hsource
  have ht := Subgroup.relIndex_mul_index hHK
  rw [correspondingFiniteIndexSubgroup_index e rho H,
    correspondingFiniteIndexSubgroup_index e rho K] at hs
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K)))
  exact hs.trans ht.symm

theorem correspondingFiniteIndexSubgroup_subgroupOf_index
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    {H K : Subgroup rho.range} (hHK : H ≤ K)
    [H.FiniteIndex] [K.FiniteIndex] :
    ((correspondingFiniteIndexSubgroup e rho H).subgroupOf
      (correspondingFiniteIndexSubgroup e rho K)).index =
      (H.subgroupOf K).index := by
  exact correspondingFiniteIndexSubgroup_relIndex e rho hHK

end

end Submission.FiniteIndexCompletionCorrespondenceChains
