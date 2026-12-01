module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedSpanAnnihilator
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalIncompleteCompleteness
open Complex CompactQuotientL2 CuspNebentypus RationalCuspAtlas
variable {q : ℕ} [NeZero q]

/-- The actual full-group incomplete Eisenstein packets at every singular rational atlas cusp. -/
def packets (χ : DirichletCharacter ℂ q) : Set (DomainL2 q) :=
  {v | ∃ i : Orbits q, Singular χ (matrix i) ∧ ∃ φ : PositiveTestSpace.space,
    v = OriginalIncompleteEisenstein.value χ (matrix i) φ}

/-- The closed complex span of actual incomplete packets, without selecting a cusp or channel. -/
def incompleteSpan (χ : DirichletCharacter ℂ q) : Submodule ℂ (DomainL2 q) :=
  (Submodule.span ℂ (packets χ)).topologicalClosure

lemma packet_mem (χ : DirichletCharacter ℂ q) (i : Orbits q)
    (hi : Singular χ (matrix i)) (φ : PositiveTestSpace.space) :
    OriginalIncompleteEisenstein.value χ (matrix i) φ ∈ incompleteSpan χ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hi, φ, rfl⟩)

/-- The original cusp space is exactly the annihilator of the actual all-cusp packet set. -/
theorem annihilator_iff (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    (∀ u ∈ packets χ, inner ℂ F u = 0) ↔ F ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  rw [← OriginalIncompleteSeparation.inner_zero_iff_mem]
  constructor
  · intro h i hi φ
    exact h _ ⟨i, hi, φ, rfl⟩
  · rintro h _ ⟨i, hi, φ, rfl⟩
    exact h i hi φ

/-- Completeness for actual incomplete Eisenstein packets at all singular cusps. -/
theorem incompleteSpan_eq (χ : DirichletCharacter ℂ q) :
    incompleteSpan χ = (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ :=
  ClosedSpanAnnihilator.closure_eq_orthogonal (packets χ)
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule (annihilator_iff χ)

/-- These two actual subspaces give a full direct orthogonal decomposition of quotient L². -/
theorem isCompl (χ : DirichletCharacter ℂ q) :
    IsCompl (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule (incompleteSpan χ) := by
  rw [incompleteSpan_eq]
  exact Submodule.isCompl_orthogonal _

lemma remainder_mem (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    OriginalPoincareParseval.remainder χ F ∈ incompleteSpan χ := by
  rw [incompleteSpan_eq]
  exact OriginalPoincareParseval.remainder_mem χ F

/-- The already constructed genuine cusp projection and its remainder give the full decomposition. -/
theorem decompose (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    (OriginalPoincareParseval.project χ F).val + OriginalPoincareParseval.remainder χ F = F ∧
      OriginalPoincareParseval.remainder χ F ∈ incompleteSpan χ ∧
      inner ℂ (OriginalPoincareParseval.project χ F).val
        (OriginalPoincareParseval.remainder χ F) = 0 := by
  refine ⟨?_, remainder_mem χ F, ?_⟩
  · exact ClosedSubspaceParseval.decompose _ F
  · exact Submodule.inner_right_of_mem_orthogonal
      (OriginalPoincareParseval.project χ F).property (OriginalPoincareParseval.remainder_mem χ F)

/-- Exact Pythagoras for the cusp part and the part in the all-cusp incomplete span. -/
theorem norm_sq_decompose (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    ‖F‖^2 = ‖(OriginalPoincareParseval.project χ F).val‖^2 +
      ‖OriginalPoincareParseval.remainder χ F‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (OriginalPoincareParseval.project χ F).val (OriginalPoincareParseval.remainder χ F)
    (decompose χ F).2.2
  rw [(decompose χ F).1] at h
  simpa only [pow_two] using h

end DirichletWeylBound.OriginalIncompleteCompleteness
