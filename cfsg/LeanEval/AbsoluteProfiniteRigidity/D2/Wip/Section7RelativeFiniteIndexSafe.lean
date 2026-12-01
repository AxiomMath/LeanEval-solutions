module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondenceModPower

@[expose] public section

/-!
# Evaluator-safe relative finite-index reduction

This is the relative finite-index argument with the finite low-index table
passed as an explicit proposition.  It avoids importing the generated
low-index search closure, whose monolithic computations are unsuitable for
the evaluator's default resource settings.
-/

open Group

namespace Submission.Section7RelativeFiniteIndexSafe

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiSurjectionReduction
open Submission.BianchiPresentationGenerators
open Submission.FiniteIndexCompletionCorrespondence
open Submission.FiniteIndexCompletionCorrespondenceModPower
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SubgroupObstruction

noncomputable section

abbrev Completion (G : Type) [Group G] := profiniteCompletion G

/-- A supplied ambient low-index table bounds every finite-index subgroup
of the representation image after completion correspondence. -/
theorem exists_modPowerAbelianization_bound_of_index_le_twelve
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (K : Subgroup rho.range) [K.FiniteIndex]
    (hKindex : K.index ≤ 12) :
    ∃ n : ℕ, 2 ≤ n ∧
      Nat.card (ModPowerAbelianization K n) ≤ n := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  letI : Group.FG rho.range := inferInstance
  have hKindex0 : K.index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨n, hn, hbound⟩ :=
    hlow K.index hKindex0 hKindex
  refine ⟨n, hn, ?_⟩
  let H : Subgroup PSL3 := correspondingFiniteIndexSubgroup e rho K
  calc
    Nat.card (ModPowerAbelianization K n) ≤
        Nat.card (ModPowerAbelianization H n) :=
      modPowerAbelianization_card_le_of_correspondence e rho K
        (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
    _ ≤ n := hbound H (correspondingFiniteIndexSubgroup_index e rho K)

/-- Consequently an image subgroup of relative index at most twelve cannot
have two independent integral homology directions. -/
theorem not_hasTwoIntegralHomologyDirections_of_index_le_twelve
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3)
    (hlow : AmbientLowIndexModPowerBound PSL3 12)
    (K : Subgroup rho.range) [K.FiniteIndex]
    (hKindex : K.index ≤ 12) :
    ¬ HasTwoIntegralHomologyDirections K := by
  intro htwo
  obtain ⟨n, hn, hupper⟩ :=
    exists_modPowerAbelianization_bound_of_index_le_twelve
      e rho hlow K hKindex
  letI : Group.FG rho.range := inferInstance
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  have hlower : n * n ≤ Nat.card (ModPowerAbelianization K n) :=
    square_le_modPowerAbelianization_card_of_twoHomologyDirections
      K hn htwo
  exact (Nat.not_lt_of_ge hupper)
    (lt_of_lt_of_le (Nat.lt_mul_self_iff.mpr (by omega)) hlower)

/-- Compact-core two-homology and an explicit low-index table force the
actual infinite representation image to have finite ambient index. -/
theorem representationRange_index_ne_zero_of_compactCore
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    (e : Completion PSL3 ≃ₜ* Completion Lambda)
    (rho : Lambda →* PSL3) (hinfinite : Infinite rho.range)
    (hcore : InfiniteIndexExceptionalSubgroupsHaveBoundedTwoHomology 12)
    (hlow : AmbientLowIndexModPowerBound PSL3 12) :
    rho.range.index ≠ 0 := by
  intro hindex
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  letI : Group.FG rho.range := inferInstance
  have hproper : rho.range ≠ ⊤ := by
    intro htop
    have h : rho.range.index = 1 := by
      rw [htop, Subgroup.index_top]
    omega
  have exceptionalCase
      (hexceptional : Subsingleton (Abelianization rho.range) ∨
        Nat.card (Abelianization rho.range) = 3) : False := by
    obtain ⟨K, hKfinite, hKindex, htwo⟩ :=
      hcore rho.range (by infer_instance) hinfinite hproper hindex
        hexceptional
    letI : K.FiniteIndex := hKfinite
    exact
      (not_hasTwoIntegralHomologyDirections_of_index_le_twelve
        e rho hlow K hKindex) htwo
  rcases subsingleton_or_nontrivial (Abelianization rho.range) with
    hsub | hnontrivial
  · exact exceptionalCase (Or.inl hsub)
  · letI : Nontrivial (Abelianization rho.range) := hnontrivial
    by_cases hcard : Nat.card (Abelianization rho.range) = 3
    · exact exceptionalCase (Or.inr hcard)
    · obtain ⟨Q, ⟨q, hq⟩, hnew⟩ :=
        hasNewFiniteQuotient_of_nonexceptional_abelianization
          rho.range hcard
      let qLambda : Lambda →* Q := q.comp rho.rangeRestrict
      have hqLambda : Function.Surjective qLambda :=
        hq.comp (MonoidHom.rangeRestrict_surjective rho)
      obtain ⟨r, hr⟩ :=
        finite_surjection_of_continuous_completion_surjection
          e.toMonoidHom e.continuous_toFun e.surjective
          qLambda hqLambda
      exact hnew r hr

end

end Submission.Section7RelativeFiniteIndexSafe
