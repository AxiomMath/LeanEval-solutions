module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicInverseTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticEisensteinRange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonquadraticLogarithmicChannel
open MeasureTheory Set CompactQuotientL2 PositiveComplexL2Tests
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual logarithmic channel inside the original quotient Hilbert space. -/
def channel : LogarithmicL2Unitary.K →ₗᵢ[ℂ] DomainL2 q :=
  (NonquadraticEisensteinEmbedding.embedding χ hχ).comp
    LogarithmicL2Unitary.equiv.symm.toLinearIsometry

/-- Literal normalization on every original compact positive test. -/
theorem channel_test (f : space) :
    channel χ hχ (LogarithmicL2Unitary.equiv (toLp f)) =
      PositivePoincareLinear.normalized χ f := by
  change NonquadraticEisensteinEmbedding.embedding χ hχ
    (LogarithmicL2Unitary.equiv.symm (LogarithmicL2Unitary.equiv (toLp f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, NonquadraticEisensteinEmbedding.embedding_toLp]

/-- Formula on the literal lifted representative, not merely an abstract test vector. -/
theorem channel_lift (f : space) :
    channel χ hχ ((LogarithmicL2Functions.memLp_lift (memLp f)).toLp
      (LogarithmicL2Functions.lift f.val)) = PositivePoincareLinear.normalized χ f := by
  rw [← LogarithmicL2Unitary.equiv_test, channel_test]

/-- Every actual compact logarithmic test has its literal original positive-height value. -/
theorem channel_compact (g : ℝ → ℂ) (hg : Continuous g) {a b : ℝ}
    (hs : Function.support g ⊆ Icc a b) (hm : MemLp g 2 volume) :
    channel χ hχ (hm.toLp g) =
      PositivePoincareLinear.normalized χ (LogarithmicInverseTests.ofLog g hg hs) := by
  change NonquadraticEisensteinEmbedding.embedding χ hχ
    (LogarithmicL2Unitary.equiv.symm (hm.toLp g)) = _
  rw [LogarithmicInverseTests.inverse_class g hg hs hm,
    NonquadraticEisensteinEmbedding.embedding_toLp]

/-- This logarithmic channel is exactly the frozen original Eisenstein channel's range. -/
theorem range_eq : Set.range (channel χ hχ) =
    Set.range (NonquadraticEisensteinEmbedding.embedding χ hχ) := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨LogarithmicL2Unitary.equiv.symm g, rfl⟩
  · rintro ⟨f, rfl⟩
    refine ⟨LogarithmicL2Unitary.equiv f, ?_⟩
    change NonquadraticEisensteinEmbedding.embedding χ hχ
      (LogarithmicL2Unitary.equiv.symm (LogarithmicL2Unitary.equiv f)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]

/-- Actual original cuspidal orthogonality follows from the original zero-mode theorem. -/
theorem range_le : (channel χ hχ).toLinearMap.range ≤
    (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  rintro z ⟨g, rfl⟩
  apply NonquadraticEisensteinRange.range_le χ hχ
  exact ⟨LogarithmicL2Unitary.equiv.symm g, rfl⟩

/-- The logarithmic channel has closed range in the original Hilbert space. -/
theorem isClosed_range : IsClosed (Set.range (channel χ hχ)) :=
  (channel χ hχ).isometry.isClosedEmbedding.isClosed_range

end DirichletWeylBound.NonquadraticLogarithmicChannel
