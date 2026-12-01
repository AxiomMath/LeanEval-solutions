module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveL2Projection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeChannelParseval
public import LeanEval.DirichletWeyl.WeylBoundDraft.ChannelResidualComparison

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspAFEProjection
open Classical Complex MeasureTheory CompactQuotientL2 AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 ≠ 1)

/-- The actual complement of the full positive-frequency cusp family, after cusp removal. -/
def defect (F : DomainL2 q) : DomainL2 q :=
  IsometricChannelDecomposition.residual (AllCuspPositiveL2Isometry.isometry χ hχ)
    (OriginalPoincareParseval.remainder χ F)

/-- Coefficients in the proved normalized full-positive wave isometry. -/
def coefficients (F : DomainL2 q) : AllCuspPositiveL2Data.H χ :=
  AllCuspPositiveL2Projection.restriction χ hχ (OriginalPoincareParseval.remainder χ F)

lemma projection_remainder (F : DomainL2 q) :
    AllCuspPositiveL2Projection.projection χ hχ (OriginalPoincareParseval.remainder χ F) =
      AllCuspPositiveL2Projection.projection χ hχ F := by
  rw [OriginalPoincareParseval.remainder, map_sub,
    AllCuspPositiveL2Projection.projection_cusp χ hχ _
      (OriginalPoincareParseval.project χ F).property, sub_zero]

/-- Every full-cusp coordinate is retained with the normalization of the actual L2 isometry. -/
lemma coefficient_inner (F G : DomainL2 q) :
    inner ℂ (coefficients χ hχ F) (coefficients χ hχ G) =
      ∑ i : SingularCusp χ, ∫ t : ℝ,
        inner ℂ ((coefficients χ hχ F i).val t) ((coefficients χ hχ G i).val t) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact L2.inner_def _ _

/-- Unconditional full-positive versus selected decomposition.  The difference is signed until
selected-range inclusion is proved; the final term is the actual full-positive defect. -/
theorem residual_inner (F G : DomainL2 q) :
    inner ℂ (OriginalFrickeChannelParseval.residual χ hχ F)
      (OriginalFrickeChannelParseval.residual χ hχ G) =
      inner ℂ (coefficients χ hχ F) (coefficients χ hχ G) -
      (2 * Real.pi)⁻¹ • (∫ t : ℝ, inner ℂ
        (OriginalFrickeChannel.standardTransform χ hχ F t)
        (OriginalFrickeChannel.standardTransform χ hχ G t)) +
      inner ℂ (defect χ hχ F) (defect χ hχ G) := by
  have h := ChannelResidualComparison.residual_inner
    (OriginalFrickeChannel.channel χ hχ) (AllCuspPositiveL2Isometry.isometry χ hχ)
    (OriginalPoincareParseval.remainder χ F) (OriginalPoincareParseval.remainder χ G)
  rw [← IsometricChannelProjection.inner_projected (OriginalFrickeChannel.channel χ hχ)] at h
  change inner ℂ (OriginalFrickeChannelParseval.residual χ hχ F)
    (OriginalFrickeChannelParseval.residual χ hχ G) =
    inner ℂ (coefficients χ hχ F) (coefficients χ hχ G) -
    inner ℂ (OriginalFrickeChannel.projection χ hχ (OriginalPoincareParseval.remainder χ F))
      (OriginalFrickeChannel.projection χ hχ (OriginalPoincareParseval.remainder χ G)) +
    inner ℂ (defect χ hχ F) (defect χ hχ G) at h
  rw [OriginalFrickeChannelParseval.projection_remainder,
    OriginalFrickeChannelParseval.projection_remainder, OriginalFrickeChannel.integral_inner] at h
  exact h

end DirichletWeylBound.AllCuspAFEProjection
