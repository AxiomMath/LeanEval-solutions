module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleFiniteIndexCompletion
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SubgroupSeparability

@[expose] public section

open CategoryTheory Group

namespace Submission.SisterBundleIndexTwoCompletionSeparation

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.CompletionSurjection
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleFiniteIndexCompletion
open Submission.SisterBundleMappingTorus

universe u

noncomputable section

abbrev Completion (G : Type u) [Group G] := profiniteCompletion G

noncomputable def completionContinuousMulEquivOfMulEquiv
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    Completion G ≃ₜ* Completion H := by
  let f : Completion G →* Completion H :=
    (completionMap e.toMonoidHom).hom.toMonoidHom
  let g : Completion H →* Completion G :=
    (completionMap e.symm.toMonoidHom).hom.toMonoidHom
  have hleftMorph :
      completionMap e.toMonoidHom ≫ completionMap e.symm.toMonoidHom =
        𝟙 (ProfiniteGrp.ProfiniteCompletion.completion (.mk G)) := by
    rw [← AbsoluteProfiniteRigidity.SubgroupSeparability.completionMap_comp]
    have he : e.symm.toMonoidHom.comp e.toMonoidHom =
        MonoidHom.id G := by
      ext x
      simp
    rw [he]
    exact ProfiniteGrp.profiniteCompletion.map_id (.mk G)
  have hrightMorph :
      completionMap e.symm.toMonoidHom ≫ completionMap e.toMonoidHom =
        𝟙 (ProfiniteGrp.ProfiniteCompletion.completion (.mk H)) := by
    rw [← AbsoluteProfiniteRigidity.SubgroupSeparability.completionMap_comp]
    have he : e.toMonoidHom.comp e.symm.toMonoidHom =
        MonoidHom.id H := by
      ext x
      simp
    rw [he]
    exact ProfiniteGrp.profiniteCompletion.map_id (.mk H)
  have hleft : Function.LeftInverse g f := by
    intro x
    have hx := ConcreteCategory.congr_hom hleftMorph x
    exact hx
  have hright : Function.RightInverse g f := by
    intro x
    have hx := ConcreteCategory.congr_hom hrightMorph x
    exact hx
  let m : Completion G ≃* Completion H :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      map_mul' := f.map_mul }
  exact
    { toMulEquiv := m
      continuous_toFun := (completionMap e.toMonoidHom).hom.continuous_toFun
      continuous_invFun :=
        (completionMap e.symm.toMonoidHom).hom.continuous_toFun }

theorem completionOpenSubgroup_comap_eta_index
    (G : Type u) [Group G] (U : Subgroup (Completion G)) [U.Normal]
    (hUOpen : IsOpen (U : Set (Completion G))) :
    (Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom U).index =
      U.index := by
  let eta : G →* Completion G :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom
  have hjoinOpen : IsOpen ((U ⊔ eta.range : Subgroup (Completion G)) :
      Set (Completion G)) := by
    let Uopen : OpenSubgroup (Completion G) :=
      { toSubgroup := U
        isOpen' := hUOpen }
    exact Subgroup.isOpen_of_openSubgroup (U ⊔ eta.range)
      (U := Uopen) le_sup_left
  have hjoin : U ⊔ eta.range = (⊤ : Subgroup (Completion G)) := by
    apply top_unique
    apply
      Submission.SisterBundleFiniteIndexCompletion.openSubgroup_le_of_comap_eta_le
        G isOpen_univ
        (Subgroup.isClosed_of_isOpen (U ⊔ eta.range) hjoinOpen)
    intro g hg
    change eta g ∈ U ⊔ eta.range
    exact (le_sup_right : eta.range ≤ U ⊔ eta.range) ⟨g, rfl⟩
  calc
    (Subgroup.comap eta U).index = U.relIndex eta.range :=
      Subgroup.index_comap U eta
    _ = U.relIndex (U ⊔ eta.range) :=
      (Subgroup.relIndex_sup_left eta.range U).symm
    _ = U.relIndex ⊤ := congrArg (U.relIndex) hjoin
    _ = U.index := Subgroup.relIndex_top_right U

theorem completionOpenSubgroup_eq_of_comap_eta_eq
    (G : Type u) [Group G]
    (A B : Subgroup (Completion G))
    (hAOpen : IsOpen (A : Set (Completion G)))
    (hBOpen : IsOpen (B : Set (Completion G)))
    (hcomap : Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom A =
      Subgroup.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (.mk G)).hom B) :
    A = B := by
  apply le_antisymm
  · apply
      Submission.SisterBundleFiniteIndexCompletion.openSubgroup_le_of_comap_eta_le
        G hAOpen (Subgroup.isClosed_of_isOpen B hBOpen)
    rw [hcomap]
  · apply
      Submission.SisterBundleFiniteIndexCompletion.openSubgroup_le_of_comap_eta_le
        G hBOpen (Subgroup.isClosed_of_isOpen A hAOpen)
    rw [hcomap]

noncomputable def completionFiniteIndexRangeEquivOpen
    {G H : Type u} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f)
    [f.range.Normal] [f.range.FiniteIndex] :
    Completion G ≃ₜ*
      (Submission.SisterBundleFiniteIndexCompletion.completionOpenNormalOfFiniteIndexNormal H
          (FiniteIndexNormalSubgroup.ofSubgroup f.range)).toSubgroup :=
  (completionContinuousMulEquivOfMulEquiv
      (MonoidHom.ofInjective hf)).trans
    (Submission.SisterBundleFiniteIndexCompletion.completionFiniteIndexSubgroupEquivOpen
      f.range)

noncomputable def completionContinuousMulEquivSubgroupMap
    {G H : Type u} [Group G] [Group H]
    (e : Completion G ≃ₜ* Completion H)
    (U : Subgroup (Completion G))
    (hUOpen : IsOpen (U : Set (Completion G))) :
    U ≃ₜ* Subgroup.map e.toMonoidHom U := by
  let m : U ≃* Subgroup.map e.toMonoidHom U :=
    e.toMulEquiv.subgroupMap U
  have hmContinuous : Continuous m := by
    change Continuous (fun x : U ↦
      (⟨e x, ⟨x, x.property, rfl⟩⟩ :
        Subgroup.map e.toMonoidHom U))
    exact e.continuous_toFun.comp continuous_subtype_val |>.subtype_mk _
  letI : CompactSpace U :=
    isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen U hUOpen).isCompact
  exact
    { toMulEquiv := m
      continuous_toFun := hmContinuous
      continuous_invFun :=
        hmContinuous.continuous_symm_of_equiv_compact_to_t2 }

theorem no_continuous_completion_equiv_degreeOne_degreeTwo :
    ¬ Nonempty
      (Completion (CyclicCoverGroup 1) ≃ₜ*
        Completion (CyclicCoverGroup 2)) := by
  rintro ⟨e⟩
  let f12 : CyclicCoverGroup 2 →* CyclicCoverGroup 1 :=
    cyclicCoverScaleHom 1 2
  let H12 : Subgroup (CyclicCoverGroup 1) := f12.range
  have hH12index : H12.index = 2 := by
    exact cyclicCoverScaleHom_range_index 1 2
  letI : H12.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (by simp [hH12index])
  letI : H12.Normal := by
    dsimp only [H12, f12]
    rw [cyclicCoverScaleHom_range]
    infer_instance
  let V12 : OpenNormalSubgroup (Completion (CyclicCoverGroup 1)) :=
    completionOpenNormalOfFiniteIndexNormal (CyclicCoverGroup 1)
      (FiniteIndexNormalSubgroup.ofSubgroup H12)
  have hV12index : V12.toSubgroup.index = 2 := by
    rw [← completionOpenSubgroup_comap_eta_index
      (CyclicCoverGroup 1) V12.toSubgroup V12.isOpen]
    rw [completionOpenNormalOfFiniteIndexNormal_comap_eta]
    exact hH12index
  let W : Subgroup (Completion (CyclicCoverGroup 2)) :=
    Subgroup.map e.toMonoidHom V12.toSubgroup
  letI : W.Normal := by
    exact (inferInstance : V12.toSubgroup.Normal).map
      e.toMonoidHom e.surjective
  have hWOpen : IsOpen (W : Set (Completion (CyclicCoverGroup 2))) := by
    dsimp only [W]
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isOpen_image.mpr V12.isOpen
  have hWindex : W.index = 2 := by
    calc
      W.index = V12.toSubgroup.index :=
        Subgroup.index_map_equiv V12.toSubgroup e.toMulEquiv
      _ = 2 := hV12index
  let eta2 : CyclicCoverGroup 2 →* Completion (CyclicCoverGroup 2) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (.mk (CyclicCoverGroup 2))).hom
  let K : Subgroup (CyclicCoverGroup 2) := Subgroup.comap eta2 W
  have hKindex : K.index = 2 := by
    calc
      K.index = W.index :=
        completionOpenSubgroup_comap_eta_index
          (CyclicCoverGroup 2) W hWOpen
      _ = 2 := hWindex
  have hK : K = (cyclicCoverScaleHom 2 2).range :=
    indexTwoSubgroup_cyclicCover_two_unique K hKindex
  let f24 : CyclicCoverGroup 4 →* CyclicCoverGroup 2 :=
    cyclicCoverScaleHom 2 2
  let H24 : Subgroup (CyclicCoverGroup 2) := f24.range
  have hH24index : H24.index = 2 := by
    exact cyclicCoverScaleHom_range_index 2 2
  letI : H24.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (by simp [hH24index])
  letI : H24.Normal := by
    dsimp only [H24, f24]
    rw [cyclicCoverScaleHom_range]
    infer_instance
  let V24 : OpenNormalSubgroup (Completion (CyclicCoverGroup 2)) :=
    completionOpenNormalOfFiniteIndexNormal (CyclicCoverGroup 2)
      (FiniteIndexNormalSubgroup.ofSubgroup H24)
  have hWV : W = V24.toSubgroup := by
    apply completionOpenSubgroup_eq_of_comap_eta_eq
      (CyclicCoverGroup 2) W V24.toSubgroup hWOpen V24.isOpen
    calc
      Subgroup.comap
          (ProfiniteGrp.ProfiniteCompletion.eta
            (.mk (CyclicCoverGroup 2))).hom W =
          K := rfl
      _ = (cyclicCoverScaleHom 2 2).range := hK
      _ = H24 := rfl
      _ = Subgroup.comap
          (ProfiniteGrp.ProfiniteCompletion.eta
            (.mk (CyclicCoverGroup 2))).hom V24.toSubgroup := by
        rw [completionOpenNormalOfFiniteIndexNormal_comap_eta]
        exact (FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup H24).symm
  let E12 : Completion (CyclicCoverGroup 2) ≃ₜ* V12.toSubgroup :=
    completionFiniteIndexRangeEquivOpen f12
      (cyclicCoverScaleHom_injective 1 2 (by decide))
  let E24 : Completion (CyclicCoverGroup 4) ≃ₜ* V24.toSubgroup :=
    completionFiniteIndexRangeEquivOpen f24
      (cyclicCoverScaleHom_injective 2 2 (by decide))
  let R0 : V12.toSubgroup ≃ₜ* W :=
    completionContinuousMulEquivSubgroupMap e V12.toSubgroup V12.isOpen
  let R : V12.toSubgroup ≃ₜ* V24.toSubgroup := by
    rw [← hWV]
    exact R0
  apply no_continuous_completion_equiv_degreeTwo_degreeFour
  exact ⟨E12.trans (R.trans E24.symm)⟩

end

end Submission.SisterBundleIndexTwoCompletionSeparation
