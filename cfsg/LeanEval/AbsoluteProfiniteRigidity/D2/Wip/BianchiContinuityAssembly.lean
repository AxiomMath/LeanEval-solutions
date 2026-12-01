module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiRigidityAssembly
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.ContinuousProfiniteHopf

@[expose] public section

open Group

namespace AbsoluteProfiniteRigidity.BianchiContinuityAssembly

open BianchiRigidityAssembly
open BianchiSurjectionReduction
open Submission.ContinuousProfiniteHopf

noncomputable section

/-- The exact automatic-continuity input needed by the Bianchi assembly:
only the supplied abstract equivalence out of the fixed Bianchi completion
must be continuous.  Compactness then supplies continuity of its inverse. -/
def CompletionEquivalenceContinuityInput : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    Continuous e

/-- One-competitor assembly.  Once continuity of the given abstract
completion equivalence is supplied, an infinite-image Bianchi
representation is onto by the Section 7 subgroup obstruction, and the
open-normal Hopf argument makes it an isomorphism.  No strong-completeness
hypothesis is used in the Hopf step. -/
theorem nonempty_bianchi_mulEquiv_of_continuous_completion_equiv
    {Lambda : Type} [Group Lambda] [Group.FG Lambda]
    [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda)
    (he : Continuous e)
    (rho : Lambda →* BianchiGroup 3)
    (hinfinite : Infinite rho.range)
    (hsubgroups : ProperInfiniteSubgroupsHaveNewFiniteQuotient) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  letI : Group.FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  let ec : profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda :=
    topologicalCompletionEquivOfContinuous e he
  have hrho : Function.Surjective rho :=
    bianchi_surjective_of_infiniteImage_of_subgroup_obstruction
      ec rho hinfinite hsubgroups
  exact nonempty_mulEquiv_of_surjective_of_continuous_completion_equiv
    e he rho hrho

/-- Final assembly with automatic continuity isolated as a single explicit
input.  Compared with the strong-completeness assembly, this theorem does
not use strong completeness to establish the profinite Hopf property. -/
theorem profinitelyRigid_bianchi_of_continuity_of_infiniteImageRepresentation
    (hcontinuous : CompletionEquivalenceContinuityInput)
    (hrep : InfiniteImageBianchiRepresentationInput)
    (hsubgroups : ProperInfiniteSubgroupsHaveNewFiniteQuotient) :
    ProfinitelyRigid (BianchiGroup 3) := by
  letI : Group.FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  obtain ⟨rho, hinfinite⟩ := hrep Lambda e
  exact nonempty_bianchi_mulEquiv_of_continuous_completion_equiv
    e (hcontinuous Lambda e) rho hinfinite hsubgroups

end

end AbsoluteProfiniteRigidity.BianchiContinuityAssembly
