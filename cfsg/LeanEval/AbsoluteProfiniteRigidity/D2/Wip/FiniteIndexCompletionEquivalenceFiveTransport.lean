module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondencePullback
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondenceChains
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCompletionSeparation
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleIndexTwoCompletionSeparation

@[expose] public section

/-!
# Transporting the Section 7 normal index-five witness

A continuous equivalence of profinite completions transports a normal
index-five subgroup with a five-dimensional mod-two abelian quotient.  The
construction uses finite-index completion correspondence with the identity
representation on the target.
-/

open Group

namespace Submission.FiniteIndexCompletionEquivalenceFiveTransport

open AbsoluteProfiniteRigidity
open Submission.FiniteIndexCompletionCorrespondence
open Submission.FiniteIndexCompletionCorrespondenceChains
open Submission.FiniteIndexCompletionCorrespondencePullback
open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleCompletionSeparation
open Submission.SisterBundleIndexTwoCompletionSeparation

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- The source subgroup corresponding to a finite-index subgroup across a
bare continuous completion equivalence. -/
def completionEquivCorrespondingSubgroup
    {G Lambda : Type} [Group G] [Group Lambda]
    (e : Completion G ≃ₜ* Completion Lambda)
    (K : Subgroup Lambda) : Subgroup G :=
  correspondingFiniteIndexSubgroup e (MonoidHom.id Lambda)
    (K.subgroupOf (MonoidHom.id Lambda).range)

/-- Bare completion correspondence preserves subgroup index. -/
theorem completionEquivCorrespondingSubgroup_index
    {G Lambda : Type} [Group G] [Group Lambda]
    (e : Completion G ≃ₜ* Completion Lambda)
    (K : Subgroup Lambda) [K.FiniteIndex] :
    (completionEquivCorrespondingSubgroup e K).index = K.index := by
  change (correspondingFiniteIndexSubgroup e (MonoidHom.id Lambda)
    (K.subgroupOf (MonoidHom.id Lambda).range)).index = K.index
  rw [correspondingFiniteIndexSubgroup_index]
  change K.relIndex (MonoidHom.id Lambda).range = K.index
  rw [show (MonoidHom.id Lambda).range = ⊤ by
    exact MonoidHom.range_eq_top.mpr Function.surjective_id,
    Subgroup.relIndex_top_right]

/-- The corresponding subgroup actually has the same profinite completion
as the target subgroup. -/
noncomputable def completionEquivCorrespondingSubgroup_completionEquiv
    {G Lambda : Type} [Group G] [Group Lambda]
    (e : Completion G ≃ₜ* Completion Lambda)
    (K : Subgroup Lambda) [K.FiniteIndex] :
    Completion (completionEquivCorrespondingSubgroup e K) ≃ₜ*
      Completion K := by
  change Completion (correspondingFiniteIndexSubgroup e
      (MonoidHom.id Lambda)
      (K.subgroupOf (MonoidHom.id Lambda).range)) ≃ₜ* Completion K
  let Epre := correspondingCompletionEquivComap e
    (MonoidHom.id Lambda) K
  let Econgr : Completion (Subgroup.comap (MonoidHom.id Lambda) K) ≃ₜ*
      Completion K :=
    completionContinuousMulEquivOfMulEquiv
      (MulEquiv.subgroupCongr (Subgroup.comap_id K))
  exact Epre.trans Econgr

/-- Bare completion correspondence preserves normality. -/
theorem completionEquivCorrespondingSubgroup_normal
    {G Lambda : Type} [Group G] [Group Lambda]
    (e : Completion G ≃ₜ* Completion Lambda)
    (K : Subgroup Lambda) [K.FiniteIndex] [K.Normal] :
    (completionEquivCorrespondingSubgroup e K).Normal := by
  let rho : Lambda →* Lambda := MonoidHom.id Lambda
  let K' : Subgroup rho.range := K.subgroupOf rho.range
  let T : Subgroup rho.range := ⊤
  have hKT : K' ≤ T := le_top
  have hnormal : (K'.subgroupOf T).Normal := by infer_instance
  letI : (K'.subgroupOf T).Normal := hnormal
  have hrel := correspondingFiniteIndexSubgroup_normal_subgroupOf
    e rho hKT
  have hTopIndex :
      (correspondingFiniteIndexSubgroup e rho T).index = 1 := by
    rw [correspondingFiniteIndexSubgroup_index, Subgroup.index_top]
  have hTop : correspondingFiniteIndexSubgroup e rho T = ⊤ :=
    Subgroup.index_eq_one.mp hTopIndex
  rw [hTop] at hrel
  refine ⟨?_⟩
  intro n hn g
  exact (Subgroup.normal_subgroupOf_iff
    (le_top : completionEquivCorrespondingSubgroup e K ≤
      (⊤ : Subgroup G))).mp hrel n g hn (Subgroup.mem_top g)

/-- The finite invariant used in Proposition 7.3: a normal subgroup of
index five whose mod-two abelianization has at least `2^5` elements. -/
def NormalIndexFiveModTwoRankFiveWitness
    (G : Type) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N.index = 5 ∧
    32 ≤ Nat.card (ModPowerAbelianization N 2)

/-- The normal index-five/mod-two-rank-five witness is invariant under a
continuous equivalence of profinite completions. -/
theorem normalIndexFiveModTwoRankFiveWitness_of_completionEquiv
    {G Lambda : Type} [Group G] [Group Lambda]
    [Group.FG G] [Group.FG Lambda]
    (e : Completion G ≃ₜ* Completion Lambda)
    (hLambda : NormalIndexFiveModTwoRankFiveWitness Lambda) :
    NormalIndexFiveModTwoRankFiveWitness G := by
  obtain ⟨K, hKnormal, hKindex, hKmod⟩ := hLambda
  have hKindex0 : K.index ≠ 0 := by omega
  letI : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr hKindex0
  letI : K.Normal := hKnormal
  let N : Subgroup G := completionEquivCorrespondingSubgroup e K
  have hNindex : N.index = 5 :=
    (completionEquivCorrespondingSubgroup_index e K).trans hKindex
  have hNindex0 : N.index ≠ 0 := by omega
  letI : N.FiniteIndex := Subgroup.finiteIndex_iff.mpr hNindex0
  letI : Group.FG N := Subgroup.fg_of_index_ne_zero N
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization N 2) :=
    modPowerAbelianization_finite N (by norm_num)
  letI : Finite (ModPowerAbelianization K 2) :=
    modPowerAbelianization_finite K (by norm_num)
  have hcard : Nat.card (ModPowerAbelianization N 2) =
      Nat.card (ModPowerAbelianization K 2) :=
    modPowerAbelianization_natCard_eq_of_continuous_completion_equiv
      (completionEquivCorrespondingSubgroup_completionEquiv e K)
  refine ⟨N, completionEquivCorrespondingSubgroup_normal e K,
    hNindex, ?_⟩
  rwa [hcard]

end

end Submission.FiniteIndexCompletionEquivalenceFiveTransport
