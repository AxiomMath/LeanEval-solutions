module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCoverEmbedding
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.ContinuousProfiniteHopf

@[expose] public section

open CategoryTheory Group

namespace Submission.SisterBundleFiniteIndexCompletion

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.ContinuousProfiniteHopf

universe u

noncomputable section

abbrev Completion (G : Type u) [Group G] := profiniteCompletion G

def completionProjection (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) :
    Completion G →* (G ⧸ N.toSubgroup) :=
  ((ProfiniteGrp.limitCone
    (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G))).π.app N).hom.toMonoidHom

@[simp] theorem completionProjection_eta (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) (x : G) :
    completionProjection G N
        (ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G) x) =
      QuotientGroup.mk x := rfl

@[simp] theorem completionProjection_eta_hom (G : Type u) [Group G]
    (N : FiniteIndexNormalSubgroup G) (x : G) :
    completionProjection G N
        ((ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom x) =
      QuotientGroup.mk x := rfl

def completionOpenNormalOfFiniteIndexNormal
    (G : Type u) [Group G] (N : FiniteIndexNormalSubgroup G) :
    OpenNormalSubgroup (Completion G) := by
  letI : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
  letI : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
  refine
    { toOpenSubgroup :=
        { toSubgroup := (completionProjection G N).ker
          isOpen' := ?_ } }
  change IsOpen ((completionProjection G N) ⁻¹' ({1} :
    Set (G ⧸ N.toSubgroup)))
  exact (isOpen_discrete ({1} : Set (G ⧸ N.toSubgroup))).preimage
    ((ProfiniteGrp.limitCone
      (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G))).π.app N).hom.continuous_toFun

theorem completionOpenNormalOfFiniteIndexNormal_comap_eta
    (G : Type u) [Group G] (N : FiniteIndexNormalSubgroup G) :
    Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
        (completionOpenNormalOfFiniteIndexNormal G N).toSubgroup =
      N.toSubgroup := by
  ext x
  change QuotientGroup.mk x = 1 ↔ x ∈ N.toSubgroup
  exact QuotientGroup.eq_one_iff x

theorem openSubgroup_le_of_comap_eta_le
    (G : Type u) [Group G]
    {A B : Subgroup (Completion G)}
    (hAOpen : IsOpen (A : Set (Completion G)))
    (hBClosed : IsClosed (B : Set (Completion G)))
    (hcomap : Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom A ≤
      Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom B) :
    A ≤ B := by
  let eta : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  have hetaDense : DenseRange eta := by
    change DenseRange
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.mk G))
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.mk G)
  intro x hxA
  by_contra hxB
  have hO : IsOpen
      ((A : Set (Completion G)) ∩ (B : Set (Completion G))ᶜ) :=
    hAOpen.inter hBClosed.isOpen_compl
  obtain ⟨g, hgA, hgB⟩ :=
    hetaDense.exists_mem_open hO ⟨x, hxA, hxB⟩
  apply hgB
  apply hcomap
  exact hgA

theorem exists_ambient_finiteIndexNormal_comap_le
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (N : FiniteIndexNormalSubgroup H) :
    ∃ M : FiniteIndexNormalSubgroup G,
      Subgroup.comap H.subtype M.toSubgroup ≤ N.toSubgroup := by
  let K : Subgroup G := Subgroup.map H.subtype N.toSubgroup
  have hKindex : K.index ≠ 0 := by
    dsimp only [K]
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := N.toSubgroup))
      (Subgroup.FiniteIndex.index_ne_zero (H := H))
  letI : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr hKindex
  let M : FiniteIndexNormalSubgroup G :=
    FiniteIndexNormalSubgroup.ofSubgroup K.normalCore
  refine ⟨M, ?_⟩
  intro x hx
  have hM : M.toSubgroup = K.normalCore :=
    FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup K.normalCore
  change (x : G) ∈ M.toSubgroup at hx
  rw [hM] at hx
  have hxK : (x : G) ∈ K := K.normalCore_le hx
  rcases hxK with ⟨y, hy, hyx⟩
  have hy_eq : y = x := Subtype.ext hyx
  change x ∈ N.toSubgroup
  rw [← hy_eq]
  exact hy

theorem completionMap_subtype_injective_of_finiteIndex
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Function.Injective (completionMap H.subtype) := by
  let etaH : H →* Completion H :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk H)).hom
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let F : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  change Function.Injective F
  rw [← F.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    have hx1 : x = 1 := by
      by_contra hxne
      have h1U : (1 : Completion H) ∈ ({x} : Set (Completion H))ᶜ := by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
          Ne.symm hxne
      obtain ⟨U, hU⟩ :=
        ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          isOpen_compl_singleton h1U
      have hxU : x ∉ U.toSubgroup := by
        intro hxU
        exact (hU hxU) rfl
      let N : FiniteIndexNormalSubgroup H :=
        U.toFiniteIndexNormalSubgroup.comap etaH
      obtain ⟨M, hM⟩ :=
        exists_ambient_finiteIndexNormal_comap_le H N
      let V : OpenNormalSubgroup (Completion G) :=
        completionOpenNormalOfFiniteIndexNormal G M
      let A : Subgroup (Completion H) :=
        Subgroup.comap F V.toSubgroup
      have hAOpen : IsOpen (A : Set (Completion H)) := by
        change IsOpen (F ⁻¹' (V.toSubgroup : Set (Completion G)))
        exact V.isOpen.preimage
          (completionMap H.subtype).hom.continuous_toFun
      have hAU : A ≤ U.toSubgroup := by
        apply openSubgroup_le_of_comap_eta_le H hAOpen
          (Subgroup.isClosed_of_isOpen U.toSubgroup U.isOpen)
        intro h hh
        change F (etaH h) ∈ V.toSubgroup at hh
        have hcompat : F (etaH h) = etaG (H.subtype h) := by
          dsimp only [F, etaH, etaG]
          exact completionMap_eta H.subtype h
        have hh' : etaG (H.subtype h) ∈ V.toSubgroup := by
          rw [← hcompat]
          exact hh
        have hhM : H.subtype h ∈ M.toSubgroup := by
          rw [← completionOpenNormalOfFiniteIndexNormal_comap_eta G M]
          exact hh'
        have hhN : h ∈ N.toSubgroup := hM hhM
        change etaH h ∈ U.toSubgroup
        change h ∈ Subgroup.comap etaH U.toSubgroup
        have hUN : U.toFiniteIndexNormalSubgroup.toSubgroup =
            U.toSubgroup :=
          rfl
        change h ∈ Subgroup.comap etaH
          U.toFiniteIndexNormalSubgroup.toSubgroup at hhN
        rw [hUN] at hhN
        exact hhN
      apply hxU
      apply hAU
      change F x ∈ V.toSubgroup
      change F x = 1 at hx
      rw [hx]
      exact V.one_mem
    simpa only [Subgroup.mem_bot] using hx1
  · exact bot_le

theorem completionMap_subtype_range_eq_openNormal_of_finiteIndex
    {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    [H.FiniteIndex] :
    ((completionMap H.subtype).hom.toMonoidHom).range =
      (completionOpenNormalOfFiniteIndexNormal G
        (FiniteIndexNormalSubgroup.ofSubgroup H)).toSubgroup := by
  let etaH : H →* Completion H :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk H)).hom
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let F : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  let N : FiniteIndexNormalSubgroup G :=
    FiniteIndexNormalSubgroup.ofSubgroup H
  let V : OpenNormalSubgroup (Completion G) :=
    completionOpenNormalOfFiniteIndexNormal G N
  have hcompat (h : H) : F (etaH h) = etaG (H.subtype h) := by
    dsimp only [F, etaH, etaG]
    exact completionMap_eta H.subtype h
  have hN : N.toSubgroup = H :=
    FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup H
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    let B : Subgroup (Completion H) := Subgroup.comap F V.toSubgroup
    have hBClosed : IsClosed (B : Set (Completion H)) := by
      change IsClosed (F ⁻¹' (V.toSubgroup : Set (Completion G)))
      exact (Subgroup.isClosed_of_isOpen V.toSubgroup V.isOpen).preimage
        (completionMap H.subtype).hom.continuous_toFun
    have htopB : (⊤ : Subgroup (Completion H)) ≤ B := by
      apply openSubgroup_le_of_comap_eta_le H isOpen_univ hBClosed
      intro h hh
      change F (etaH h) ∈ V.toSubgroup
      rw [hcompat h]
      change completionProjection G N (etaG (H.subtype h)) = 1
      dsimp only [etaG]
      rw [completionProjection_eta_hom, QuotientGroup.eq_one_iff]
      rw [hN]
      exact h.property
    exact htopB (Subgroup.mem_top x)
  · apply openSubgroup_le_of_comap_eta_le G V.isOpen
      ((completionMap H.subtype).hom.continuous_toFun.isClosedMap.isClosed_range)
    intro g hg
    have hgN : g ∈ N.toSubgroup := by
      change completionProjection G N (etaG g) = 1 at hg
      dsimp only [etaG] at hg
      rw [completionProjection_eta_hom] at hg
      exact (QuotientGroup.eq_one_iff g).mp hg
    have hgH : g ∈ H := by
      rw [hN] at hgN
      exact hgN
    refine ⟨etaH ⟨g, hgH⟩, ?_⟩
    exact hcompat ⟨g, hgH⟩

noncomputable def completionFiniteIndexSubgroupEquivOpen
    {G : Type u} [Group G] (H : Subgroup G) [H.Normal]
    [H.FiniteIndex] :
    Completion H ≃ₜ*
      (completionOpenNormalOfFiniteIndexNormal G
        (FiniteIndexNormalSubgroup.ofSubgroup H)).toSubgroup := by
  let F : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  let V : OpenNormalSubgroup (Completion G) :=
    completionOpenNormalOfFiniteIndexNormal G
      (FiniteIndexNormalSubgroup.ofSubgroup H)
  have hRange : F.range = V.toSubgroup :=
    completionMap_subtype_range_eq_openNormal_of_finiteIndex H
  have hFV (x : Completion H) : F x ∈ V.toSubgroup := by
    rw [← hRange]
    exact ⟨x, rfl⟩
  let f : Completion H →* V.toSubgroup := F.codRestrict V.toSubgroup hFV
  have hfInjective : Function.Injective f := by
    intro x y hxy
    apply completionMap_subtype_injective_of_finiteIndex H
    exact congrArg Subtype.val hxy
  have hfSurjective : Function.Surjective f := by
    intro y
    have hy : (y : Completion G) ∈ F.range := by
      rw [hRange]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    exact Subtype.ext hx
  let e : Completion H ≃* V.toSubgroup :=
    MulEquiv.ofBijective f ⟨hfInjective, hfSurjective⟩
  have heContinuous : Continuous e := by
    change Continuous f
    exact (completionMap H.subtype).hom.continuous_toFun.subtype_mk hFV
  exact
    { toMulEquiv := e
      continuous_toFun := heContinuous
      continuous_invFun :=
        heContinuous.continuous_symm_of_equiv_compact_to_t2 }

end

end Submission.SisterBundleFiniteIndexCompletion
