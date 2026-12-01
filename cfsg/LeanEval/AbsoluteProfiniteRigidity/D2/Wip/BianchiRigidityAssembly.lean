module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiEtaRestriction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiSeparableSurjection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.BianchiSurjectionReduction
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.CompletionSurjection
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.EisensteinBridge
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteAttempt
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SubgroupSeparability

@[expose] public section

open Group

namespace AbsoluteProfiniteRigidity.BianchiRigidityAssembly

open BianchiEtaRestriction BianchiSurjectionReduction CompletionSurjection
  SubgroupSeparability

noncomputable section

/-- Upgrade an abstract equivalence of completions using strong completeness
of the Bianchi completion.  Compactness supplies continuity of the inverse,
so no second strong-completeness assumption is required. -/
def upgradedCompletionEquiv
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    {Lambda : Type} [Group Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda) :
    profiniteCompletion (BianchiGroup 3) ≃ₜ*
      profiniteCompletion Lambda :=
  Submission.StrongCompleteAttempt.completionContinuousMulEquivOfStronglyComplete
    hsc e

/-- The genuinely deep Section 7 input, isolated from all formal completion
bookkeeping.  It allows a change of marking of the Bianchi completion before
requiring the dense representation to land in the discrete Bianchi copy and
hit its three explicit generators. -/
def EtaRangeAndGeneratorInput
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    HasAligningCompletionAutomorphism (upgradedCompletionEquiv hsc e)

/-- One-competitor assembly: after changing the completion marking, the
finite landing certificate and the three generator hits restrict the dense
completion representation to a bijection of the discrete groups. -/
theorem nonempty_bianchi_mulEquiv_of_eta_inputs
    {Lambda : Type} [Group Lambda] [ResiduallyFinite Lambda]
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda)
    (halign : HasAligningCompletionAutomorphism
      (upgradedCompletionEquiv hsc e)) :
    Nonempty (BianchiGroup 3 ≃* Lambda) := by
  exact nonempty_mulEquiv_of_aligningCompletionAutomorphism
    (upgradedCompletionEquiv hsc e) halign

/-- Conditional complete theorem.  All elementary and completion-theoretic
parts of Theorem 7.1 are discharged here; the sole mathematical input left is
`EtaRangeAndGeneratorInput`, a precise formulation of the paper's
Galois-rigidity and low-index subgroup analysis. -/
theorem profinitelyRigid_bianchi_of_eta_inputs
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (hdeep : EtaRangeAndGeneratorInput hsc) :
    ProfinitelyRigid (BianchiGroup 3) := by
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  exact nonempty_bianchi_mulEquiv_of_eta_inputs hsc e (hdeep Lambda e)

/-- The weaker paper-style input obtained from the separability argument: it
is enough to arrange that the completion-compatible discrete image has finite
index. -/
def FiniteIndexLandingInput
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    HasFiniteIndexLandingAutomorphism (upgradedCompletionEquiv hsc e)

/-- Conditional assembly using only finite-index landing.  The algebraic
separability theorem forces the compatible image to be all of the Bianchi
group. -/
theorem profinitelyRigid_bianchi_of_finiteIndexLanding
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (hdeep : FiniteIndexLandingInput hsc) :
    ProfinitelyRigid (BianchiGroup 3) := by
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  exact nonempty_mulEquiv_of_finiteIndexLandingAutomorphism
    (upgradedCompletionEquiv hsc e) (hdeep Lambda e)

/-- A finite-level formulation of the representation-theoretic input.  It
asks for a Bianchi representation with finite-index image that is onto after
composition with every finite quotient of the Bianchi group. -/
def FiniteQuotientCompatibleRepresentationInput : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [FG Lambda] [ResiduallyFinite Lambda]
    (_e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    ∃ rho : Lambda →* BianchiGroup 3,
      HasFullFiniteQuotientImage rho ∧ rho.range.FiniteIndex

/-- Finite-quotient compatibility plus finite-index image is sufficient for
the final Hopfian argument.  This avoids asking the arithmetic construction
to hit literal points of the dense canonical completion image. -/
theorem profinitelyRigid_bianchi_of_finiteQuotientCompatibleRepresentation
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (hrep : FiniteQuotientCompatibleRepresentationInput) :
    ProfinitelyRigid (BianchiGroup 3) := by
  letI : FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  obtain ⟨rho, hfull, hindex⟩ := hrep Lambda e
  letI : rho.range.FiniteIndex := hindex
  letI : Group.FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  have hrho : Function.Surjective rho :=
    surjective_of_fullFiniteQuotientImage_of_finiteIndex rho hfull
  have hfinite : FiniteNormalSubgroupsOfEachIndex
      (profiniteCompletion (BianchiGroup 3)) :=
    Submission.StrongCompleteAttempt.completion_finiteNormalSubgroupsOfEachIndex
      hsc
  exact nonempty_mulEquiv_of_surjective hfinite e rho hrho

/-- The weakest paper-shaped representation input: construct any Bianchi
representation whose proper image would possess a finite quotient unavailable
to the ambient Bianchi group. -/
def NewFiniteQuotientRepresentationInput
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3)))) : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [FG Lambda] [ResiduallyFinite Lambda]
    (e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    ∃ rho : Lambda →* BianchiGroup 3,
      rho.range ≠ ⊤ → HasNewFiniteQuotient rho.range

/-- The new-finite-quotient obstruction transports across the completion
equivalence, forces the representation onto, and the profinite Hopf theorem
then forces it to be an isomorphism. -/
theorem profinitelyRigid_bianchi_of_newFiniteQuotientRepresentation
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (hrep : NewFiniteQuotientRepresentationInput hsc) :
    ProfinitelyRigid (BianchiGroup 3) := by
  letI : FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  let ec := upgradedCompletionEquiv hsc e
  obtain ⟨rho, hobstruction⟩ := hrep Lambda e
  letI : Group.FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  have hfinite : FiniteNormalSubgroupsOfEachIndex
      (profiniteCompletion (BianchiGroup 3)) :=
    Submission.StrongCompleteAttempt.completion_finiteNormalSubgroupsOfEachIndex
      hsc
  exact bianchi_mulEquiv_of_new_finite_quotient_obstruction
    hfinite ec rho hobstruction

/-- The representation-theoretic half of the paper's argument, stripped of
the subsequent Kleinian subgroup analysis: the competitor has a
Bianchi-valued representation with infinite image. -/
def InfiniteImageBianchiRepresentationInput : Prop :=
  ∀ (Lambda : Type) [Group Lambda] [FG Lambda] [ResiduallyFinite Lambda]
    (_e : profiniteCompletion (BianchiGroup 3) ≃*
      profiniteCompletion Lambda),
    ∃ rho : Lambda →* BianchiGroup 3,
      Infinite rho.range

/-- Exact two-part blueprint for the remaining Bianchi argument: arithmetic
representation theory supplies an infinite-image Bianchi representation,
and the geometric Section 7 theorem supplies a new finite quotient for every
proper finitely generated infinite image. -/
theorem profinitelyRigid_bianchi_of_infiniteImageRepresentation
    (hsc : StronglyComplete
      (ProfiniteGrp.ProfiniteCompletion.completion
        (.mk (BianchiGroup 3))))
    (hrep : InfiniteImageBianchiRepresentationInput)
    (hsubgroups : ProperInfiniteSubgroupsHaveNewFiniteQuotient) :
    ProfinitelyRigid (BianchiGroup 3) := by
  letI : FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  refine ⟨Submission.bianchiGroup_fg,
    Submission.bianchiGroup_residuallyFinite 3, ?_⟩
  intro Lambda _ _ _ hcompletion
  obtain ⟨e⟩ := hcompletion
  let ec := upgradedCompletionEquiv hsc e
  obtain ⟨rho, hinfinite⟩ := hrep Lambda e
  letI : Group.FG (BianchiGroup 3) := Submission.bianchiGroup_fg
  have hrho : Function.Surjective rho :=
    bianchi_surjective_of_infiniteImage_of_subgroup_obstruction
      ec rho hinfinite hsubgroups
  have hfinite : FiniteNormalSubgroupsOfEachIndex
      (profiniteCompletion (BianchiGroup 3)) :=
    Submission.StrongCompleteAttempt.completion_finiteNormalSubgroupsOfEachIndex
      hsc
  exact nonempty_mulEquiv_of_surjective hfinite e rho hrho

end

end AbsoluteProfiniteRigidity.BianchiRigidityAssembly
