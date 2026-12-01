module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFiniteIndexCompletion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SubgroupSeparability

@[expose] public section

/-!
# Finite-index correspondence under a completion epimorphism

If a continuous epimorphism between profinite completions is obtained from a
completion equivalence followed by a surjective discrete representation, an
open subgroup on the target pulls back to an open subgroup on the source.
Intersecting with the canonical dense discrete copy gives a subgroup of the
same index.  This file proves that its profinite completion maps continuously
and surjectively onto the completion of the original target subgroup.

This is the formal completion-correspondence step used in Section 7 of the
paper.  No subgroup classification or geometric input is included here.
-/

open CategoryTheory Group

namespace Submission.FiniteIndexCompletionCorrespondence

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open AbsoluteProfiniteRigidity.SubgroupSeparability
open Submission.SisterBundleFiniteIndexCompletion

universe u

noncomputable section

abbrev Completion (G : Type u) [Group G] := profiniteCompletion G

/-- The closed range in the ambient completion of the completion of a
finite-index subgroup. -/
def completionFiniteIndexSubgroupRange
    {G : Type u} [Group G] (H : Subgroup G) :
    Subgroup (Completion G) :=
  ((completionMap H.subtype).hom.toMonoidHom).range

theorem completionFiniteIndexSubgroupRange_isClosed
    {G : Type u} [Group G] (H : Subgroup G) :
    IsClosed (completionFiniteIndexSubgroupRange H : Set (Completion G)) :=
  (completionMap H.subtype).hom.continuous_toFun.isClosedMap.isClosed_range

/-- The completion range of a finite-index subgroup is open.  Its normal
core supplies an open normal subgroup contained in that range. -/
theorem completionFiniteIndexSubgroupRange_isOpen
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    IsOpen (completionFiniteIndexSubgroupRange H : Set (Completion G)) := by
  let N : Subgroup G := H.normalCore
  letI : N.Normal := Subgroup.normalCore_normal H
  letI : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  let i : N →* H :=
    { toFun := fun x ↦ ⟨x, H.normalCore_le x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let V : OpenNormalSubgroup (Completion G) :=
    completionOpenNormalOfFiniteIndexNormal G
      (FiniteIndexNormalSubgroup.ofSubgroup N)
  have hVrange :
      V.toSubgroup =
        ((completionMap N.subtype).hom.toMonoidHom).range := by
    exact
      (completionMap_subtype_range_eq_openNormal_of_finiteIndex N).symm
  have hle : V.toSubgroup ≤ completionFiniteIndexSubgroupRange H := by
    rw [hVrange]
    rintro y ⟨x, rfl⟩
    refine ⟨(completionMap i).hom.toMonoidHom x, ?_⟩
    have hcomp := completionMap_comp i H.subtype
    have hx := ConcreteCategory.congr_hom hcomp x
    exact hx.symm
  let Vopen : OpenSubgroup (Completion G) :=
    { toSubgroup := V.toSubgroup
      isOpen' := V.isOpen }
  exact Subgroup.isOpen_of_openSubgroup
    (completionFiniteIndexSubgroupRange H) (U := Vopen) hle

/-- An open subgroup of a profinite completion has the same index as its
intersection with the canonical dense discrete copy.  Normality is not
needed. -/
theorem completionOpenSubgroup_comap_eta_index
    (G : Type u) [Group G] (U : Subgroup (Completion G))
    (hUOpen : IsOpen (U : Set (Completion G))) :
    (Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom U).index =
      U.index := by
  let eta : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let H : Subgroup G := Subgroup.comap eta U
  let f : G ⧸ H → Completion G ⧸ U :=
    Quotient.map eta (by
      intro a b hab
      change (QuotientGroup.leftRel H) a b at hab
      change (QuotientGroup.leftRel U) (eta a) (eta b)
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      change eta (a⁻¹ * b) ∈ U at hab
      simpa using hab)
  have hfInjective : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    change (QuotientGroup.leftRel H) x y
    rw [QuotientGroup.leftRel_apply]
    change eta (x⁻¹ * y) ∈ U
    change (f (x : G ⧸ H)) = f (y : G ⧸ H) at hxy
    have hm : (eta x)⁻¹ * eta y ∈ U :=
      (QuotientGroup.eq).mp hxy
    simpa using hm
  have hetaDense : DenseRange eta := by
    change DenseRange
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.mk G))
    exact ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.mk G)
  have hfSurjective : Function.Surjective f := by
    intro z
    refine Quotient.inductionOn z ?_
    intro x
    let O : Set (Completion G) :=
      (fun y ↦ y⁻¹ * x) ⁻¹' (U : Set (Completion G))
    have hOOpen : IsOpen O :=
      hUOpen.preimage (continuous_inv.mul continuous_const)
    have hxO : x ∈ O := by
      change x⁻¹ * x ∈ U
      simp
    obtain ⟨g, hg⟩ := hetaDense.exists_mem_open hOOpen ⟨x, hxO⟩
    refine ⟨(g : G ⧸ H), ?_⟩
    apply (QuotientGroup.eq).mpr
    exact hg
  rw [show Subgroup.comap eta U = H by rfl,
    Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hfInjective, hfSurjective⟩)

/-- The completion range remembers exactly the original finite-index
subgroup on the canonical dense discrete copy. -/
theorem completionFiniteIndexSubgroupRange_comap_eta
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
        (completionFiniteIndexSubgroupRange H) = H := by
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let etaH : H →* Completion H :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk H)).hom
  let F : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  let N : Subgroup G := H.normalCore
  letI : N.Normal := Subgroup.normalCore_normal H
  letI : N.FiniteIndex := Subgroup.finiteIndex_normalCore H
  let NN : FiniteIndexNormalSubgroup G :=
    FiniteIndexNormalSubgroup.ofSubgroup N
  let Q := G ⧸ NN.toSubgroup
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  let p : Completion G →* Q := completionProjection G NN
  let q : G →* Q := QuotientGroup.mk' NN.toSubgroup
  let T : Subgroup Q := Subgroup.map q H
  let P : Completion H →* Q := p.comp F
  let B : Subgroup (Completion H) := Subgroup.comap P T
  have hPContinuous : Continuous P := by
    exact
      ((ProfiniteGrp.limitCone
        (ProfiniteGrp.ProfiniteCompletion.diagram (.mk G))).π.app NN).hom.continuous_toFun.comp
        (completionMap H.subtype).hom.continuous_toFun
  have hTClosed : IsClosed (T : Set Q) := by
    exact (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hBClosed : IsClosed (B : Set (Completion H)) := by
    exact hTClosed.preimage hPContinuous
  have htopB : (⊤ : Subgroup (Completion H)) ≤ B := by
    apply openSubgroup_le_of_comap_eta_le H isOpen_univ hBClosed
    intro h _
    change P (etaH h) ∈ T
    have hcompat : F (etaH h) = etaG (H.subtype h) := by
      dsimp only [F, etaH, etaG]
      exact completionMap_eta H.subtype h
    refine ⟨h, h.property, ?_⟩
    change q h = P (etaH h)
    rw [show P (etaH h) = p (F (etaH h)) by rfl, hcompat]
    dsimp only [q, p, etaG]
    rw [completionProjection_eta_hom]
    rfl
  apply le_antisymm
  · intro g hg
    change etaG g ∈ completionFiniteIndexSubgroupRange H at hg
    rcases hg with ⟨x, hx⟩
    have hxB : x ∈ B := htopB (Subgroup.mem_top x)
    change P x ∈ T at hxB
    have hgT : q g ∈ T := by
      rw [show q g = p (etaG g) by
        dsimp only [q, p, etaG]
        rw [completionProjection_eta_hom]
        rfl]
      rw [← hx]
      exact hxB
    rcases hgT with ⟨h, hh, heq⟩
    have hdivN : g / h ∈ N := by
      have hdivNN : g / h ∈ NN.toSubgroup := by
        apply QuotientGroup.eq_iff_div_mem.mp
        exact heq.symm
      rw [FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup N] at hdivNN
      exact hdivNN
    have hdivH : g / h ∈ H := H.normalCore_le hdivN
    rw [← div_mul_cancel g h]
    exact H.mul_mem hdivH hh
  · intro g hg
    change etaG g ∈ completionFiniteIndexSubgroupRange H
    refine ⟨etaH ⟨g, hg⟩, ?_⟩
    exact completionMap_eta H.subtype ⟨g, hg⟩

/-- The completion of a finite-index subgroup is continuously equivalent to
its (open) range in the ambient completion. -/
noncomputable def completionFiniteIndexSubgroupEquivRange
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Completion H ≃ₜ* completionFiniteIndexSubgroupRange H := by
  let F : Completion H →* Completion G :=
    (completionMap H.subtype).hom.toMonoidHom
  let f : Completion H →* completionFiniteIndexSubgroupRange H :=
    F.rangeRestrict
  have hfInjective : Function.Injective f := by
    intro x y hxy
    apply completionMap_subtype_injective_of_finiteIndex H
    exact congrArg Subtype.val hxy
  have hfSurjective : Function.Surjective f :=
    MonoidHom.rangeRestrict_surjective F
  let e : Completion H ≃* completionFiniteIndexSubgroupRange H :=
    MulEquiv.ofBijective f ⟨hfInjective, hfSurjective⟩
  have heContinuous : Continuous e := by
    change Continuous f
    exact (completionMap H.subtype).hom.continuous_toFun.subtype_mk _
  exact
    { toMulEquiv := e
      continuous_toFun := heContinuous
      continuous_invFun :=
        heContinuous.continuous_symm_of_equiv_compact_to_t2 }

/-- Every open subgroup of a profinite completion is canonically realized
as the completion of its intersection with the dense discrete copy. -/
noncomputable def completionComapOpenSubgroupEquiv
    (G : Type u) [Group G] (U : Subgroup (Completion G))
    (hUOpen : IsOpen (U : Set (Completion G))) :
    Completion (Subgroup.comap
      (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom U) ≃ₜ* U := by
  let eta : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let H : Subgroup G := Subgroup.comap eta U
  letI : Finite (Completion G ⧸ U) :=
    Subgroup.quotient_finite_of_isOpen U hUOpen
  have hUindex : U.index ≠ 0 :=
    Subgroup.index_ne_zero_iff_finite.mpr (by infer_instance)
  have hHindex : H.index ≠ 0 := by
    rw [completionOpenSubgroup_comap_eta_index G U hUOpen]
    exact hUindex
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hHindex
  have hrangeOpen :
      IsOpen (completionFiniteIndexSubgroupRange H : Set (Completion G)) :=
    completionFiniteIndexSubgroupRange_isOpen H
  have hrangeEq : completionFiniteIndexSubgroupRange H = U := by
    apply le_antisymm
    · apply openSubgroup_le_of_comap_eta_le G hrangeOpen
        (Subgroup.isClosed_of_isOpen U hUOpen)
      rw [completionFiniteIndexSubgroupRange_comap_eta H]
    · apply openSubgroup_le_of_comap_eta_le G hUOpen
        (completionFiniteIndexSubgroupRange_isClosed H)
      rw [completionFiniteIndexSubgroupRange_comap_eta H]
  change Completion H ≃ₜ* U
  rw [← hrangeEq]
  exact completionFiniteIndexSubgroupEquivRange H

/-- The continuous completion epimorphism induced by a completion
equivalence and a surjective representation onto its range. -/
def completionRangeComposite
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A) :
    Completion G →* Completion rho.range :=
  (completionMap rho.rangeRestrict).hom.toMonoidHom.comp e.toMonoidHom

theorem completionRangeComposite_continuous
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A) :
    Continuous (completionRangeComposite e rho) :=
  (completionMap rho.rangeRestrict).hom.continuous_toFun.comp
    e.continuous_toFun

theorem completionRangeComposite_surjective
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A) :
    Function.Surjective (completionRangeComposite e rho) :=
  (completionMap_surjective rho.rangeRestrict
    (MonoidHom.rangeRestrict_surjective rho)).comp e.surjective

/-- The source subgroup corresponding to a finite-index subgroup of the
representation range. -/
def correspondingFiniteIndexSubgroup
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) : Subgroup G :=
  Subgroup.comap
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
    (Subgroup.comap (completionRangeComposite e rho)
      (completionFiniteIndexSubgroupRange K))

theorem correspondingFiniteIndexSubgroup_index
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    (correspondingFiniteIndexSubgroup e rho K).index = K.index := by
  let F : Completion G →* Completion rho.range :=
    completionRangeComposite e rho
  let V : Subgroup (Completion rho.range) :=
    completionFiniteIndexSubgroupRange K
  let U : Subgroup (Completion G) := Subgroup.comap F V
  have hVOpen : IsOpen (V : Set (Completion rho.range)) :=
    completionFiniteIndexSubgroupRange_isOpen K
  have hUOpen : IsOpen (U : Set (Completion G)) :=
    hVOpen.preimage (completionRangeComposite_continuous e rho)
  calc
    (correspondingFiniteIndexSubgroup e rho K).index = U.index :=
      completionOpenSubgroup_comap_eta_index G U hUOpen
    _ = V.index :=
      Subgroup.index_comap_of_surjective V
        (completionRangeComposite_surjective e rho)
    _ = K.index := by
      rw [← completionOpenSubgroup_comap_eta_index rho.range V hVOpen,
        completionFiniteIndexSubgroupRange_comap_eta K]

/-- The completion-level map supplied by finite-index correspondence. -/
noncomputable def correspondingCompletionMap
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    Completion (correspondingFiniteIndexSubgroup e rho K) →*
      Completion K := by
  let F : Completion G →* Completion rho.range :=
    completionRangeComposite e rho
  let V : Subgroup (Completion rho.range) :=
    completionFiniteIndexSubgroupRange K
  let U : Subgroup (Completion G) := Subgroup.comap F V
  have hVOpen : IsOpen (V : Set (Completion rho.range)) :=
    completionFiniteIndexSubgroupRange_isOpen K
  have hUOpen : IsOpen (U : Set (Completion G)) :=
    hVOpen.preimage (completionRangeComposite_continuous e rho)
  let Esource :
      Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ* U :=
    completionComapOpenSubgroupEquiv G U hUOpen
  let Etarget : Completion K ≃ₜ* V :=
    completionFiniteIndexSubgroupEquivRange K
  let restrict : U →* V := F.subgroupComap V
  exact Etarget.symm.toMonoidHom.comp
    (restrict.comp Esource.toMonoidHom)

theorem correspondingCompletionMap_continuous
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    Continuous (correspondingCompletionMap e rho K) := by
  let F : Completion G →* Completion rho.range :=
    completionRangeComposite e rho
  let V : Subgroup (Completion rho.range) :=
    completionFiniteIndexSubgroupRange K
  let U : Subgroup (Completion G) := Subgroup.comap F V
  have hVOpen : IsOpen (V : Set (Completion rho.range)) :=
    completionFiniteIndexSubgroupRange_isOpen K
  have hUOpen : IsOpen (U : Set (Completion G)) :=
    hVOpen.preimage (completionRangeComposite_continuous e rho)
  let Esource :
      Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ* U :=
    completionComapOpenSubgroupEquiv G U hUOpen
  let Etarget : Completion K ≃ₜ* V :=
    completionFiniteIndexSubgroupEquivRange K
  let restrict : U →* V := F.subgroupComap V
  have hrestrict : Continuous restrict :=
    (completionRangeComposite_continuous e rho).comp
      continuous_subtype_val |>.subtype_mk _
  exact Etarget.symm.continuous_toFun.comp
    (hrestrict.comp Esource.continuous_toFun)

theorem correspondingCompletionMap_surjective
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    Function.Surjective (correspondingCompletionMap e rho K) := by
  let F : Completion G →* Completion rho.range :=
    completionRangeComposite e rho
  let V : Subgroup (Completion rho.range) :=
    completionFiniteIndexSubgroupRange K
  let U : Subgroup (Completion G) := Subgroup.comap F V
  have hVOpen : IsOpen (V : Set (Completion rho.range)) :=
    completionFiniteIndexSubgroupRange_isOpen K
  have hUOpen : IsOpen (U : Set (Completion G)) :=
    hVOpen.preimage (completionRangeComposite_continuous e rho)
  let Esource :
      Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ* U :=
    completionComapOpenSubgroupEquiv G U hUOpen
  let Etarget : Completion K ≃ₜ* V :=
    completionFiniteIndexSubgroupEquivRange K
  let restrict : U →* V := F.subgroupComap V
  have hrestrict : Function.Surjective restrict :=
    MonoidHom.subgroupComap_surjective_of_surjective F V
      (completionRangeComposite_surjective e rho)
  exact Etarget.symm.surjective.comp
    (hrestrict.comp Esource.surjective)

/-- A continuous epimorphism of profinite completions transports every
finite quotient of the target back to the source. -/
theorem finite_surjection_of_continuous_completion_surjection
    {G H Q : Type u} [Group G] [Group H] [Group Q] [Finite Q]
    (F : Completion G →* Completion H) (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F)
    (q : H →* Q) (hq : Function.Surjective q) :
    ∃ r : G →* Q, Function.Surjective r := by
  let T : Completion G →* Completion Q :=
    (completionMap q).hom.toMonoidHom.comp F
  have hTContinuous : Continuous T :=
    (completionMap q).hom.continuous_toFun.comp hFContinuous
  have hTSurjective : Function.Surjective T :=
    (completionMap_surjective q hq).comp hFSurjective
  let etaG : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  let rCompletion : G →* Completion Q := T.comp etaG
  have hrDense : DenseRange rCompletion := by
    have h := hTSurjective.denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange (.mk G)) hTContinuous
    change DenseRange
      (T ∘ ProfiniteGrp.ProfiniteCompletion.etaFn (.mk G))
    exact h
  let eQ :=
    AbsoluteProfiniteRigidity.CompletionReconstruct.finiteMulEquivCompletion Q
  letI : Finite (Completion Q) :=
    Finite.of_injective eQ.symm eQ.symm.injective
  have hrClosed : IsClosed (Set.range rCompletion) :=
    (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  have hrSurjective : Function.Surjective rCompletion := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hrClosed,
      hrDense.closure_range]
  let r : G →* Q := eQ.symm.toMonoidHom.comp rCompletion
  exact ⟨r, eQ.symm.surjective.comp hrSurjective⟩

/-- Finite-quotient form of the Section 7 correspondence theorem. -/
theorem exists_sameIndex_finite_quotient_transfer
    {G Lambda A Q : Type u} [Group G] [Group Lambda] [Group A]
    [Group Q] [Finite Q]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex]
    (q : K →* Q) (hq : Function.Surjective q) :
    ∃ H : Subgroup G, H.index = K.index ∧
      ∃ r : H →* Q, Function.Surjective r := by
  let H : Subgroup G := correspondingFiniteIndexSubgroup e rho K
  refine ⟨H, correspondingFiniteIndexSubgroup_index e rho K, ?_⟩
  exact finite_surjection_of_continuous_completion_surjection
    (correspondingCompletionMap e rho K)
    (correspondingCompletionMap_continuous e rho K)
    (correspondingCompletionMap_surjective e rho K) q hq

/-- Evaluator-facing package: every finite-index subgroup of the
representation range has a same-index source correspondent whose completion
maps onto it continuously. -/
theorem exists_sameIndex_continuous_completion_surjection
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex] :
    ∃ H : Subgroup G, H.index = K.index ∧
      ∃ f : Completion H →* Completion K,
        Continuous f ∧ Function.Surjective f := by
  refine ⟨correspondingFiniteIndexSubgroup e rho K,
    correspondingFiniteIndexSubgroup_index e rho K,
    correspondingCompletionMap e rho K,
    correspondingCompletionMap_continuous e rho K,
    correspondingCompletionMap_surjective e rho K⟩

end

end Submission.FiniteIndexCompletionCorrespondence
