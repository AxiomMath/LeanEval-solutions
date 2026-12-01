module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FreeFibreModTwo
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleProfiniteBase

@[expose] public section

open Group

namespace Submission.SisterFibreIntersectionTop

open AbsoluteProfiniteRigidity
open Submission.FreeFibreModTwo
open Submission.SisterBundleProfiniteBase
open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleFibreContainingSubgroup
open Submission.SisterBundleIndexTwoCompletionEpimorphism
open Submission.SisterBundleMappingTorus

noncomputable section

/-- A completion epimorphism from the sister bundle onto a finite-index
subgroup forces that subgroup to contain the entire free fibre. -/
theorem fibreIntersection_eq_top_of_continuous_completionEpi
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex]
    (P : profiniteCompletion (CyclicCoverGroup 1) →*
      profiniteCompletion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    fibreIntersection J = ⊤ := by
  let K : Subgroup FibreGroup := fibreIntersection J
  letI : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    dsimp only [K, fibreIntersection]
    rw [Subgroup.index_comap]
    exact Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mp
      (Subgroup.isFiniteRelIndex_of_finiteIndex
        (H := J) (K := SemidirectProduct.inl.range)))
  by_contra hproper
  have hlower : 8 ≤ Nat.card (ModPowerAbelianization K 2) :=
    eight_le_modPowerAbelianization_two K hproper
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization FibreGroup 2) :=
    modPowerAbelianization_finite FibreGroup (by norm_num)
  letI : Finite (ModPowerAbelianization K 2) :=
    modPowerAbelianization_finite K (by norm_num)
  obtain ⟨d, himage⟩ :=
    exists_rightImage_eq_baseScaleHom_range J
  have hd : d ≠ 0 :=
    rightImage_scale_degree_ne_zero J d himage
  obtain ⟨F, hFcontinuous, hFsurjective⟩ :=
    exists_continuous_surjective_completionFibreIntersectionMap
      J d hd himage P hPcontinuous hPsurjective
  have hupper : Nat.card (ModPowerAbelianization K 2) ≤
      Nat.card (ModPowerAbelianization FibreGroup 2) := by
    exact modPowerAbelianization_card_le_of_continuous_completionEpi
      F hFcontinuous hFsurjective
  have hfour := fibreGroup_modTwo_card_le_four
  omega

/-- The same conclusion when the source is merely identified with the
degree-one sister bundle at the level of profinite completions. -/
theorem fibre_range_le_of_sourceCompletionEquiv_of_continuous_completionEpi
    {G : Type} [Group G]
    (J : Subgroup (CyclicCoverGroup 1)) [J.FiniteIndex]
    (eSource : profiniteCompletion G ≃ₜ*
      profiniteCompletion (CyclicCoverGroup 1))
    (P : profiniteCompletion G →* profiniteCompletion J)
    (hPcontinuous : Continuous P)
    (hPsurjective : Function.Surjective P) :
    SemidirectProduct.inl.range ≤ J := by
  let P' : profiniteCompletion (CyclicCoverGroup 1) →*
      profiniteCompletion J :=
    P.comp eSource.symm.toMonoidHom
  have hP'continuous : Continuous P' :=
    hPcontinuous.comp eSource.symm.continuous_toFun
  have hP'surjective : Function.Surjective P' :=
    hPsurjective.comp eSource.symm.surjective
  have htop : fibreIntersection J = ⊤ :=
    fibreIntersection_eq_top_of_continuous_completionEpi
      J P' hP'continuous hP'surjective
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  have hg : g ∈ fibreIntersection J := by
    rw [htop]
    exact Subgroup.mem_top g
  exact hg

end

end Submission.SisterFibreIntersectionTop
