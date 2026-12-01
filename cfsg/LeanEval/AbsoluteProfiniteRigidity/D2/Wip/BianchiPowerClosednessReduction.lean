module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiPresentationPowerIndex
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiAutomaticContinuityBaire
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteClosedPower

@[expose] public section

/-!
# Closed-power reduction for Bianchi automatic continuity

The explicit presentation bounds the power-subgroup indices in every finite
Bianchi quotient whenever `6 ∤ n`.  Combining that calculation with the
closed-power stabilization theorem leaves only:

* closedness of the algebraic power subgroups of the Bianchi completion;
* uniform finite-quotient indices at exponents divisible by six.

This is strictly weaker than asking for a uniform finite-quotient width at
every exponent: such a width is one sufficient way to prove closedness.
-/

namespace Submission.BianchiPowerClosednessReduction

open AbsoluteProfiniteRigidity
open AbsoluteProfiniteRigidity.BianchiContinuityAssembly
open Submission.BianchiAutomaticContinuity
open Submission.BianchiPresentationPowerIndex
open Submission.StrongCompleteAttempt

noncomputable section

/-- Uniform power-subgroup index bounds over actual finite Bianchi
quotients, with no width component. -/
def UniformBianchiFiniteQuotientPowerIndexBounds : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ bound : ℕ,
    ∀ (F : Type) [Group F] [Finite F]
      (f : BianchiGroup 3 →* F),
      Function.Surjective f → (powerSubgroup F n).index ≤ bound

/-- The presentation supplies all index bounds away from multiples of six,
so the localized six-divisible input supplies the complete index package. -/
theorem uniformBianchiFiniteQuotientPowerIndexBounds_of_sixDivisible
    (hsix : SixDivisibleBianchiFiniteQuotientPowerIndexBounds) :
    UniformBianchiFiniteQuotientPowerIndexBounds := by
  intro n hn
  by_cases hsixn : 6 ∣ n
  · exact hsix n hn hsixn
  · refine ⟨3, ?_⟩
    intro F _ _ f hf
    exact bianchiFiniteQuotient_powerSubgroup_index_le_three
      F f hf hsixn

/-- Actual finite-quotient index bounds transfer to all continuous finite
quotients of the profinite completion through its dense canonical image. -/
theorem completion_hasUniformFiniteQuotientPowerIndexBounds
    (hindex : UniformBianchiFiniteQuotientPowerIndexBounds) :
    HasUniformFiniteQuotientPowerIndexBounds
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))) := by
  intro n hn
  obtain ⟨bound, hbound⟩ := hindex n hn
  refine ⟨bound, ?_⟩
  intro N
  letI : Finite
      (profiniteCompletion (BianchiGroup 3) ⧸ N.toSubgroup) :=
    inferInstance
  exact hbound
    (profiniteCompletion (BianchiGroup 3) ⧸ N.toSubgroup)
    ((QuotientGroup.mk' N.toSubgroup).comp
      (ProfiniteGrp.ProfiniteCompletion.eta
        (.mk (BianchiGroup 3))).hom)
    (completion_quotient_comp_eta_surjective (BianchiGroup 3) N)

/-- The residual closedness input after separating index stabilization from
bounded power width. -/
def ClosedBianchiCompletionPowerSubgroups : Prop :=
  HasClosedPowerSubgroups
    (ProfiniteGrp.ProfiniteCompletion.completion
      (.mk (BianchiGroup 3)))

/-- Closedness plus the remaining six-divisible index bounds gives exactly
the automatic continuity required by the final rigidity assembly. -/
theorem completionEquivalenceContinuityInput_of_closedPowerSubgroups_of_sixDivisible
    (hclosed : ClosedBianchiCompletionPowerSubgroups)
    (hsix : SixDivisibleBianchiFiniteQuotientPowerIndexBounds) :
    CompletionEquivalenceContinuityInput := by
  apply completionEquivalenceContinuityInput_of_stronglyComplete
  exact
    stronglyComplete_of_closedPowerSubgroups_of_uniformFiniteQuotientPowerIndexBounds
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))
      hclosed
      (completion_hasUniformFiniteQuotientPowerIndexBounds
        (uniformBianchiFiniteQuotientPowerIndexBounds_of_sixDivisible hsix))

end

end Submission.BianchiPowerClosednessReduction
