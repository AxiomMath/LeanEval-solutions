module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteCompleteness

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLogDensity
open Complex CompactQuotientL2 AllCuspLogPackets CompactLogCuspTests
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The concrete set of all singular-cusp compact-log packets. -/
def packets : Set (DomainL2 q) := {v | ∃ i : SingularCusp χ, ∃ g : Test, v=packet χ i g}

lemma packets_eq : packets χ = OriginalIncompleteCompleteness.packets χ := by
  ext F
  constructor
  · rintro ⟨⟨i,hi⟩,g,rfl⟩
    exact ⟨i,hi,toHeight g,rfl⟩
  · rintro ⟨i,hi,φ,rfl⟩
    refine ⟨⟨i,hi⟩,ofHeight φ,?_⟩
    rw [packet_eq_original, toHeight_ofHeight]

/-- The annihilator characterization uses actual packets and the actual original cusp space. -/
theorem annihilator_iff (F : DomainL2 q) :
    (∀ v ∈ packets χ, inner ℂ F v=0) ↔ F ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  rw [packets_eq]
  exact OriginalIncompleteCompleteness.annihilator_iff χ F

/-- Compact logarithmic parametrization preserves the exact all-cusp generating theorem. -/
theorem closure_span : (Submodule.span ℂ (packets χ)).topologicalClosure =
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  rw [packets_eq]
  exact OriginalIncompleteCompleteness.incompleteSpan_eq χ

end DirichletWeylBound.AllCuspLogDensity
