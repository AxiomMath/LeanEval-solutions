module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticEisensteinEmbedding
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePoincareOrthogonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonquadraticEisensteinRange
open Complex MeasureTheory CompactQuotientL2 PositiveComplexL2Tests PositivePoincareLinear
open NonquadraticEisensteinEmbedding
variable {q : ℕ} [NeZero q]

/-- Every normalized compact positive Poincare test is orthogonal to every original cuspidal vector. -/
theorem inner_normalized_eq_zero (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) (f : space) :
    inner ℂ F (normalized χ f) = 0 :=
  PositivePoincareOrthogonal.inner_eq_zero_of_mode χ F
    (OriginalInfinityZeroMode.mode_one_zero χ F hF) f

/-- Orthogonality extends by the proved test density to every actual positive-axis L² input. -/
theorem inner_embedding_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
    (F : DomainL2 q) (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) (g : H) :
    inner ℂ F (embedding χ hχ g) = 0 := by
  refine PositiveComplexL2Density.denseRange_toLp.induction_on
    (p := fun g => inner ℂ F (embedding χ hχ g) = 0) g
    (isClosed_eq (continuous_const.inner (embedding χ hχ).continuous) continuous_const) ?_
  intro f
  rw [embedding_toLp]
  exact inner_normalized_eq_zero χ F hF f

/-- The genuine nonquadratic Eisenstein channel lies in the original cuspidal orthogonal complement. -/
theorem range_le (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1) :
    (embedding χ hχ).toLinearMap.range ≤ (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  rintro v ⟨g,rfl⟩
  rw [Submodule.mem_orthogonal]
  intro F hF
  exact inner_embedding_eq_zero χ hχ F hF g

/-- Actual original Hilbert-space consumer: exact P0(y*f) on a proved dense test space,
a linear isometry on all positive-axis L², and range in the true cuspidal complement. -/
theorem exists_isometric_channel (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1) :
    ∃ J : H →ₗᵢ[ℂ] DomainL2 q,
      (∀ f : space, J (toLp f) = normalized χ f) ∧
      Set.range J ⊆ (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  refine ⟨embedding χ hχ,embedding_toLp χ hχ,?_⟩
  rintro v ⟨g,rfl⟩
  exact range_le χ hχ (LinearMap.mem_range_self _ g)

end DirichletWeylBound.NonquadraticEisensteinRange
