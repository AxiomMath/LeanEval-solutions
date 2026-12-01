module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteCompleteness
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalIncompleteResidual
open Complex CompactQuotientL2 OriginalIncompleteCompleteness
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual selected Fricke projection lies in the full all-cusp incomplete span. -/
theorem projection_mem (F : DomainL2 q) :
    OriginalFrickeChannel.projection χ hχ F ∈ incompleteSpan χ := by
  rw [incompleteSpan_eq, Submodule.mem_orthogonal]
  intro G hG
  have h := (OriginalFrickeChannel.projection χ hχ).adjoint_inner_left F G
  rw [OriginalFrickeChannel.selfadjoint, OriginalFrickeChannel.projection_cusp χ hχ G hG,
    inner_zero_left] at h
  exact h.symm

/-- The actual remaining spectral vector belongs to the full all-cusp incomplete span. -/
theorem residual_mem (F : DomainL2 q) :
    OriginalFrickeChannelParseval.residual χ hχ F ∈ incompleteSpan χ := by
  exact (incompleteSpan χ).sub_mem (remainder_mem χ F)
    (projection_mem χ hχ (OriginalPoincareParseval.remainder χ F))

/-- The all-cusp component splits into the genuine selected projection and its genuine residual. -/
theorem decompose (F : DomainL2 q) :
    OriginalFrickeChannel.projection χ hχ F + OriginalFrickeChannelParseval.residual χ hχ F =
      OriginalPoincareParseval.remainder χ F ∧
    OriginalFrickeChannelParseval.residual χ hχ F ∈ incompleteSpan χ ∧
    inner ℂ (OriginalFrickeChannel.projection χ hχ F)
      (OriginalFrickeChannelParseval.residual χ hχ F) = 0 := by
  have hp := OriginalFrickeChannelParseval.projection_remainder χ hχ F
  refine ⟨?_, residual_mem χ hχ F, ?_⟩
  · rw [← hp]
    exact IsometricChannelDecomposition.decompose (OriginalFrickeChannel.channel χ hχ) _
  · rw [← hp]
    exact IsometricChannelDecomposition.projected_residual_inner
      (OriginalFrickeChannel.channel χ hχ) _ _

end DirichletWeylBound.OriginalIncompleteResidual
