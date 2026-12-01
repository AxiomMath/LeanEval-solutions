module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionSeparation

@[expose] public section

/-!
# No completion epimorphism from the sister bundle to its double cover

The final degree-two case in the paper starts with a continuous epimorphism
from the completion of the sister bundle to the completion of its double
cyclic cover.  Pulling back the latter's unique index-two subgroup, and then
intersecting with the dense discrete copy, identifies the source subgroup
with its own double cover.  Restriction would therefore give a continuous
epimorphism from the degree-two completion to the degree-four completion.
The explicit `(Z/3)^2` quotient of the latter rules this out.
-/

open CategoryTheory Group

namespace Submission.SisterBundleIndexTwoCompletionEpimorphism

open AbsoluteProfiniteRigidity
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleDegreeTwoObstruction
open Submission.SisterBundleFiniteIndexCompletion
open Submission.SisterBundleIndexTwoCompletionSeparation
open Submission.SisterBundleMappingTorus
open Submission.SisterBundleModPower

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- There is no continuous epimorphism from the profinite completion of the
degree-one sister cyclic cover to that of the degree-two cover.  This is the
precise completion-level obstruction used in the paper's exceptional
`d = 2` branch. -/
theorem no_continuous_surjective_completionHom_degreeOne_degreeTwo
    (F : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup 2))
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) : False := by
  let f24 : CyclicCoverGroup 4 →* CyclicCoverGroup 2 :=
    cyclicCoverScaleHom 2 2
  let H24 : Subgroup (CyclicCoverGroup 2) := f24.range
  have hH24index : H24.index = 2 := by
    exact cyclicCoverScaleHom_range_index 2 2
  let _ : H24.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (by simp [hH24index])
  let _ : H24.Normal := by
    dsimp only [H24, f24]
    rw [cyclicCoverScaleHom_range]
    infer_instance
  let V24 : OpenNormalSubgroup (Completion (CyclicCoverGroup 2)) :=
    completionOpenNormalOfFiniteIndexNormal (CyclicCoverGroup 2)
      (FiniteIndexNormalSubgroup.ofSubgroup H24)
  have hV24index : V24.toSubgroup.index = 2 := by
    rw [← Submission.SisterBundleIndexTwoCompletionSeparation.completionOpenSubgroup_comap_eta_index
      (CyclicCoverGroup 2) V24.toSubgroup V24.isOpen]
    rw [completionOpenNormalOfFiniteIndexNormal_comap_eta]
    exact hH24index

  let U : Subgroup (Completion (CyclicCoverGroup 1)) :=
    Subgroup.comap F V24.toSubgroup
  have hUOpen : IsOpen (U : Set (Completion (CyclicCoverGroup 1))) :=
    V24.isOpen.preimage hFContinuous
  have hUindex : U.index = 2 := by
    calc
      U.index = V24.toSubgroup.index :=
        Subgroup.index_comap_of_surjective V24.toSubgroup hFSurjective
      _ = 2 := hV24index
  let eta1 : CyclicCoverGroup 1 →* Completion (CyclicCoverGroup 1) :=
    (ProfiniteGrp.ProfiniteCompletion.eta
      (.mk (CyclicCoverGroup 1))).hom
  let K : Subgroup (CyclicCoverGroup 1) := Subgroup.comap eta1 U
  have hKindex : K.index = 2 := by
    calc
      K.index = U.index :=
        Submission.SisterBundleIndexTwoCompletionSeparation.completionOpenSubgroup_comap_eta_index
          (CyclicCoverGroup 1) U hUOpen
      _ = 2 := hUindex
  have hK : K = (cyclicCoverScaleHom 1 2).range :=
    indexTwoSubgroup_cyclicCover_one_unique K hKindex

  let f12 : CyclicCoverGroup 2 →* CyclicCoverGroup 1 :=
    cyclicCoverScaleHom 1 2
  let H12 : Subgroup (CyclicCoverGroup 1) := f12.range
  have hH12index : H12.index = 2 := by
    exact cyclicCoverScaleHom_range_index 1 2
  let _ : H12.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (by simp [hH12index])
  let _ : H12.Normal := by
    dsimp only [H12, f12]
    rw [cyclicCoverScaleHom_range]
    infer_instance
  let V12 : OpenNormalSubgroup (Completion (CyclicCoverGroup 1)) :=
    completionOpenNormalOfFiniteIndexNormal (CyclicCoverGroup 1)
      (FiniteIndexNormalSubgroup.ofSubgroup H12)
  have hUV : U = V12.toSubgroup := by
    apply completionOpenSubgroup_eq_of_comap_eta_eq
      (CyclicCoverGroup 1) U V12.toSubgroup hUOpen V12.isOpen
    calc
      Subgroup.comap
          (ProfiniteGrp.ProfiniteCompletion.eta
            (.mk (CyclicCoverGroup 1))).hom U =
          K := rfl
      _ = (cyclicCoverScaleHom 1 2).range := hK
      _ = H12 := rfl
      _ = Subgroup.comap
          (ProfiniteGrp.ProfiniteCompletion.eta
            (.mk (CyclicCoverGroup 1))).hom V12.toSubgroup := by
        rw [completionOpenNormalOfFiniteIndexNormal_comap_eta]
        exact (FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup H12).symm

  let E12 : Completion (CyclicCoverGroup 2) ≃ₜ* V12.toSubgroup :=
    completionFiniteIndexRangeEquivOpen f12
      (cyclicCoverScaleHom_injective 1 2 (by decide))
  let E24 : Completion (CyclicCoverGroup 4) ≃ₜ* V24.toSubgroup :=
    completionFiniteIndexRangeEquivOpen f24
      (cyclicCoverScaleHom_injective 2 2 (by decide))
  let i : V12.toSubgroup →* U :=
    Subgroup.inclusion (by rw [hUV])
  let R : V12.toSubgroup →* V24.toSubgroup :=
    (F.subgroupComap V24.toSubgroup).comp i
  have hRContinuous : Continuous R := by
    exact (hFContinuous.comp continuous_subtype_val).subtype_mk _
  have hRSurjective : Function.Surjective R := by
    intro y
    obtain ⟨x, hx⟩ := hFSurjective (y : Completion (CyclicCoverGroup 2))
    have hxU : x ∈ U := by
      change F x ∈ V24.toSubgroup
      rw [hx]
      exact y.property
    have hxV12 : x ∈ V12.toSubgroup := by
      rw [← hUV]
      exact hxU
    refine ⟨⟨x, hxV12⟩, ?_⟩
    apply Subtype.ext
    exact hx
  let T : Completion (CyclicCoverGroup 2) →*
      Completion (CyclicCoverGroup 4) :=
    E24.symm.toMonoidHom.comp (R.comp E12.toMonoidHom)
  have hTContinuous : Continuous T :=
    E24.symm.continuous_toFun.comp
      (hRContinuous.comp E12.continuous_toFun)
  have hTSurjective : Function.Surjective T :=
    E24.symm.surjective.comp (hRSurjective.comp E12.surjective)
  let _ : Finite DegreeTwoObstructionQuotient := by infer_instance
  obtain ⟨r, hr⟩ :=
    finite_surjection_of_continuous_completion_surjection
      T hTContinuous hTSurjective degreeFourModThreeHom
        degreeFourModThreeHom_surjective
  exact not_exists_surjective_degreeTwo_modThreeHom ⟨r, hr⟩

/-- The epimorphism obstruction is unchanged after replacing its source and
target by abstractly isomorphic discrete models. -/
theorem false_of_continuous_completionEpi_of_degreeOne_degreeTwo_models
    {G H : Type} [Group G] [Group H]
    (eG : G ≃* CyclicCoverGroup 1)
    (eH : H ≃* CyclicCoverGroup 2)
    (F : Completion G →* Completion H)
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) : False := by
  let EG : Completion G ≃ₜ* Completion (CyclicCoverGroup 1) :=
    completionContinuousMulEquivOfMulEquiv eG
  let EH : Completion H ≃ₜ* Completion (CyclicCoverGroup 2) :=
    completionContinuousMulEquivOfMulEquiv eH
  let T : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup 2) :=
    EH.toMonoidHom.comp (F.comp EG.symm.toMonoidHom)
  have hTContinuous : Continuous T :=
    EH.continuous_toFun.comp
      (hFContinuous.comp EG.symm.continuous_toFun)
  have hTSurjective : Function.Surjective T :=
    EH.surjective.comp (hFSurjective.comp EG.symm.surjective)
  exact no_continuous_surjective_completionHom_degreeOne_degreeTwo
    T hTContinuous hTSurjective

/-- Direct finite-index-correspondence form of the paper's `d = 2` step.
If the source subgroup selected by completion correspondence is the sister
bundle and the target subgroup is its double cyclic cover, the canonical
correspondence epimorphism is impossible. -/
theorem false_of_correspondingFiniteIndexSubgroups_degreeOne_degreeTwo
    {G Lambda A : Type} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda)
    (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex]
    (eSource : correspondingFiniteIndexSubgroup e rho K ≃*
      CyclicCoverGroup 1)
    (eTarget : K ≃* CyclicCoverGroup 2) : False := by
  exact false_of_continuous_completionEpi_of_degreeOne_degreeTwo_models
    eSource eTarget
    (correspondingCompletionMap e rho K)
    (correspondingCompletionMap_continuous e rho K)
    (correspondingCompletionMap_surjective e rho K)

/-- A continuous completion epimorphism transfers the target's finite
mod-power abelianization back to a quotient of the source's corresponding
mod-power abelianization. -/
theorem modPowerAbelianization_card_le_of_continuous_completionEpi
    {G H : Type} [Group G] [Group H]
    {n : ℕ} [Finite (ModPowerAbelianization G n)]
    [Finite (ModPowerAbelianization H n)]
    (F : Completion G →* Completion H)
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) :
    Nat.card (ModPowerAbelianization H n) ≤
      Nat.card (ModPowerAbelianization G n) := by
  obtain ⟨r, hr⟩ :=
    finite_surjection_of_continuous_completion_surjection
      F hFContinuous hFSurjective (modPowerQuotientHom H n)
        (modPowerQuotientHom_surjective H n)
  have hrAb : Function.Surjective (Abelianization.lift r) := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    exact ⟨Abelianization.of x, by
      simpa only [Abelianization.lift_apply_of] using hx⟩
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (modPowerAbelianization_pow_eq_one H n)
      (Abelianization.lift r) hrAb
  exact Nat.card_le_card_of_surjective rbar hrbar

/-- For every cyclic degree at least three, the determinant-controlled
mod-power quotient already rules out a continuous completion epimorphism
from the sister bundle. -/
theorem no_continuous_surjective_completionHom_degreeOne_degree_ge_three
    {d : ℕ} (hd : 3 ≤ d)
    (F : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup d))
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) : False := by
  let n := Nat.card (TorsionQuotient d)
  have hn : n ≠ 0 := by
    have hcard := torsionQuotient_natCard_gt_five hd
    omega
  let _ : Finite (TorsionQuotient 1) := torsionQuotient_one_finite
  let _ : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  let _ : Finite (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    cyclicCoverModPower_finite 1 hn
  let _ : Finite (ModPowerAbelianization (CyclicCoverGroup d) n) :=
    cyclicCoverModPower_finite d hn
  have hle :
      Nat.card (ModPowerAbelianization (CyclicCoverGroup d) n) ≤
        Nat.card (ModPowerAbelianization (CyclicCoverGroup 1) n) :=
    modPowerAbelianization_card_le_of_continuous_completionEpi
      F hFContinuous hFSurjective
  exact (Nat.not_lt_of_ge hle)
    (cyclicCover_one_modPower_card_lt_degree_ge_three hd)

/-- Unified sister-bundle statement: no proper cyclic cover of degree at
least two can be the target of a continuous completion epimorphism. -/
theorem no_continuous_surjective_completionHom_degreeOne_degree_ge_two
    {d : ℕ} (hd : 2 ≤ d)
    (F : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup d))
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) : False := by
  by_cases hd2 : d = 2
  · subst d
    exact no_continuous_surjective_completionHom_degreeOne_degreeTwo
      F hFContinuous hFSurjective
  · exact
      no_continuous_surjective_completionHom_degreeOne_degree_ge_three
        (by omega) F hFContinuous hFSurjective

/-- Model-independent form of the unified cyclic-cover obstruction. -/
theorem false_of_continuous_completionEpi_of_degreeOne_degree_ge_two_models
    {G H : Type} [Group G] [Group H]
    {d : ℕ} (hd : 2 ≤ d)
    (eG : G ≃* CyclicCoverGroup 1)
    (eH : H ≃* CyclicCoverGroup d)
    (F : Completion G →* Completion H)
    (hFContinuous : Continuous F)
    (hFSurjective : Function.Surjective F) : False := by
  let EG : Completion G ≃ₜ* Completion (CyclicCoverGroup 1) :=
    completionContinuousMulEquivOfMulEquiv eG
  let EH : Completion H ≃ₜ* Completion (CyclicCoverGroup d) :=
    completionContinuousMulEquivOfMulEquiv eH
  let T : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup d) :=
    EH.toMonoidHom.comp (F.comp EG.symm.toMonoidHom)
  exact no_continuous_surjective_completionHom_degreeOne_degree_ge_two
    hd T
    (EH.continuous_toFun.comp
      (hFContinuous.comp EG.symm.continuous_toFun))
    (EH.surjective.comp (hFSurjective.comp EG.symm.surjective))

/-- Complete cyclic-cover collapse for finite-index correspondence.  Once
the source correspondent is identified with the sister bundle, no target
modeled on a cyclic cover of degree at least two can occur. -/
theorem false_of_correspondingFiniteIndexSubgroups_degreeOne_degree_ge_two
    {G Lambda A : Type} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda)
    (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex]
    {d : ℕ} (hd : 2 ≤ d)
    (eSource : correspondingFiniteIndexSubgroup e rho K ≃*
      CyclicCoverGroup 1)
    (eTarget : K ≃* CyclicCoverGroup d) : False := by
  exact
    false_of_continuous_completionEpi_of_degreeOne_degree_ge_two_models
      hd eSource eTarget
      (correspondingCompletionMap e rho K)
      (correspondingCompletionMap_continuous e rho K)
      (correspondingCompletionMap_surjective e rho K)

/-- Completion-level form of the cyclic-cover obstruction.  This is the
form furnished by finite-index subgroup correspondence in the paper: the
source correspondent need only have the same profinite completion as the
degree-one sister bundle; no discrete isomorphism is required. -/
theorem false_of_correspondingFiniteIndexSubgroups_of_sourceCompletionEquiv_degreeOne_degree_ge_two
    {G Lambda A : Type} [Group G] [Group Lambda] [Group A]
    (e : Completion G ≃ₜ* Completion Lambda)
    (rho : Lambda →* A)
    (K : Subgroup rho.range) [K.FiniteIndex]
    {d : ℕ} (hd : 2 ≤ d)
    (eSource : Completion (correspondingFiniteIndexSubgroup e rho K) ≃ₜ*
      Completion (CyclicCoverGroup 1))
    (eTarget : K ≃* CyclicCoverGroup d) : False := by
  let ETarget : Completion K ≃ₜ* Completion (CyclicCoverGroup d) :=
    completionContinuousMulEquivOfMulEquiv eTarget
  let F : Completion (CyclicCoverGroup 1) →*
      Completion (CyclicCoverGroup d) :=
    ETarget.toMonoidHom.comp
      ((correspondingCompletionMap e rho K).comp
        eSource.symm.toMonoidHom)
  exact no_continuous_surjective_completionHom_degreeOne_degree_ge_two
    hd F
    (ETarget.continuous_toFun.comp
      ((correspondingCompletionMap_continuous e rho K).comp
        eSource.symm.continuous_toFun))
    (ETarget.surjective.comp
      ((correspondingCompletionMap_surjective e rho K).comp
        eSource.symm.surjective))

/-- Bundled negation form of the same obstruction. -/
theorem no_continuous_completionEpi_degreeOne_degreeTwo :
    ¬ ∃ F : Completion (CyclicCoverGroup 1) →*
        Completion (CyclicCoverGroup 2),
      Continuous F ∧ Function.Surjective F := by
  rintro ⟨F, hFContinuous, hFSurjective⟩
  exact no_continuous_surjective_completionHom_degreeOne_degreeTwo
    F hFContinuous hFSurjective

end

end Submission.SisterBundleIndexTwoCompletionEpimorphism
