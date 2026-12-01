module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteResidual
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReducingOrthogonalProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalResidualProjection
open Complex CompactQuotientL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The already defined original cusp projection as a bounded endomorphism. -/
def cuspProjection : DomainL2 q →L[ℂ] DomainL2 q :=
  (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.starProjection

lemma cuspProjection_apply (F : DomainL2 q) :
    cuspProjection χ F = (OriginalPoincareParseval.project χ F).val := rfl

/-- The actual residual endomorphism, subtracting exactly the cusp and selected Fricke projections. -/
def projection : DomainL2 q →L[ℂ] DomainL2 q :=
  ContinuousLinearMap.id ℂ _ - cuspProjection χ - OriginalFrickeChannel.projection χ hχ

lemma projection_apply (F : DomainL2 q) :
    projection χ hχ F = OriginalFrickeChannelParseval.residual χ hχ F := by
  change F - (OriginalPoincareParseval.project χ F).val -
    OriginalFrickeChannel.projection χ hχ F = _
  unfold OriginalFrickeChannelParseval.residual IsometricChannelDecomposition.residual
  rw [show IsometricChannelProjection.projection (OriginalFrickeChannel.channel χ hχ)
      (OriginalPoincareParseval.remainder χ F) = OriginalFrickeChannel.projection χ hχ F from
    OriginalFrickeChannelParseval.projection_remainder χ hχ F]
  rfl

lemma symmetric : (projection χ hχ).IsSymmetric := by
  intro F G
  change inner ℂ (F - (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.starProjection F -
    OriginalFrickeChannel.projection χ hχ F) G =
    inner ℂ F (G - (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.starProjection G -
      OriginalFrickeChannel.projection χ hχ G)
  simp only [inner_sub_left, inner_sub_right]
  have hc := (CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.starProjection_isSymmetric F G
  have hj := (OriginalFrickeChannel.projection χ hχ).adjoint_inner_left G F
  rw [OriginalFrickeChannel.selfadjoint] at hj
  exact congrArg₂ (· - ·) (congrArg (inner ℂ F G - ·) hc) hj

lemma selfAdjoint : IsSelfAdjoint (projection χ hχ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symmetric χ hχ)

lemma mem_incompleteSpan (F : DomainL2 q) :
    projection χ hχ F ∈ OriginalIncompleteCompleteness.incompleteSpan χ := by
  rw [projection_apply]
  exact OriginalIncompleteResidual.residual_mem χ hχ F

lemma cusp_projection_zero (F : DomainL2 q) : cuspProjection χ (projection χ hχ F) = 0 := by
  have hm := mem_incompleteSpan χ hχ F
  rw [OriginalIncompleteCompleteness.incompleteSpan_eq] at hm
  change ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.orthogonalProjectionOnto
    (projection χ hχ F)).val = 0
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hm]
  rfl

lemma channel_projection_zero (F : DomainL2 q) :
    OriginalFrickeChannel.projection χ hχ (projection χ hχ F) = 0 := by
  rw [projection_apply]
  change OriginalFrickeChannel.channel χ hχ
    (IsometricChannelProjection.restriction (OriginalFrickeChannel.channel χ hχ)
      (IsometricChannelDecomposition.residual (OriginalFrickeChannel.channel χ hχ)
        (OriginalPoincareParseval.remainder χ F))) = 0
  rw [IsometricChannelDecomposition.restriction_residual, map_zero]

lemma idempotent (F : DomainL2 q) : projection χ hχ (projection χ hχ F) = projection χ hχ F := by
  change projection χ hχ F - cuspProjection χ (projection χ hχ F) -
    OriginalFrickeChannel.projection χ hχ (projection χ hχ F) = _
  rw [cusp_projection_zero, channel_projection_zero, sub_zero, sub_zero]

lemma isIdempotent : IsIdempotentElem (projection χ hχ) := by
  apply ContinuousLinearMap.ext
  intro F
  exact idempotent χ hχ F

lemma isStarProjection : IsStarProjection (projection χ hχ) :=
  ⟨isIdempotent χ hχ, selfAdjoint χ hχ⟩

lemma positive : (projection χ hχ).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection χ hχ)

lemma norm_le_one : ‖projection χ hχ‖ ≤ 1 := (isStarProjection χ hχ).norm_le

lemma orthogonal_cusp (F G : DomainL2 q) (hG : G ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    inner ℂ G (projection χ hχ F) = 0 := by
  have hm := mem_incompleteSpan χ hχ F
  rw [OriginalIncompleteCompleteness.incompleteSpan_eq] at hm
  exact Submodule.inner_right_of_mem_orthogonal hG hm

lemma orthogonal_channel (F : DomainL2 q) (g : LogarithmicL2Unitary.K) :
    inner ℂ (projection χ hχ F) (OriginalFrickeChannel.channel χ hχ g) = 0 := by
  rw [projection_apply]
  change inner ℂ (IsometricChannelDecomposition.residual (OriginalFrickeChannel.channel χ hχ)
    (OriginalPoincareParseval.remainder χ F)) (OriginalFrickeChannel.channel χ hχ g) = 0
  rw [← IsometricChannelProjection.inner_restriction,
    IsometricChannelDecomposition.restriction_residual, inner_zero_left]

/-- The closed range of the genuine residual projector; no artificial spectrum is added. -/
def residualSpace : ClosedSubmodule ℂ (DomainL2 q) :=
  ⟨(projection χ hχ).range, ContinuousLinearMap.IsIdempotentElem.isClosed_range (isIdempotent χ hχ)⟩

lemma mem_residualSpace_iff (F : DomainL2 q) :
    F ∈ residualSpace χ hχ ↔ projection χ hχ F = F := by
  constructor
  · rintro ⟨G, rfl⟩
    exact idempotent χ hχ G
  · intro h
    exact ⟨F, h⟩

end DirichletWeylBound.OriginalResidualProjection
