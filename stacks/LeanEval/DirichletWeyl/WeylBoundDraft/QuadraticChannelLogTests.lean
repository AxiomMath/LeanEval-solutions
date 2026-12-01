module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPoincareConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogFourierTests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticChannelLogTests
open Complex MeasureTheory Set CompactQuotientL2 NormalizedIncompleteLaplacian
open OriginalLogFourierTests
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)

/-- The same actual smooth logarithmic test, now in the quadratic synthesis test space. -/
def test (φ : PositiveTestSpace.space) : CompactSmoothL2Tests.space :=
  ⟨logTest φ, LogarithmicL2Tests.contDiff_lift (smooth_profile φ), LogarithmicL2Tests.compact_lift (profile φ)⟩

lemma test_toLp (φ : PositiveTestSpace.space) :
    CompactSmoothL2Tests.toLp (test φ) = (logTest φ).toLp 2 volume := by
  apply Lp.ext
  exact (CompactSmoothL2Tests.toLp_ae (test φ)).trans ((logTest φ).coeFn_toLp 2 volume).symm

lemma profile_test (φ : PositiveTestSpace.space) :
    QuadraticLogMoment.profile (test φ).val = OriginalIncompleteEisenstein.heightTest φ := by
  funext y
  by_cases hy : 0 < y
  · change (y:ℂ) * LogarithmicInverseTests.unlift (LogarithmicL2Functions.lift (profile φ).val) y = _
    rw [LogarithmicInverseTests.unlift_pos _ hy, LogarithmicL2Functions.lower_lift _ hy]
    exact congrFun (height_profile φ) y
  · have hz : φ.val y = 0 := image_eq_zero_of_notMem_tsupport
      (fun hm => hy (φ.property.2.2 hm))
    simp [QuadraticLogMoment.profile, LogarithmicInverseTests.unlift, hy,
      OriginalIncompleteEisenstein.heightTest, hz]

lemma poincare_test (φ : PositiveTestSpace.space) :
    PositivePoincareLinear.value χ (QuadraticBoundedSynthesis.profileMap (test φ)) =
      OriginalIncompleteEisenstein.value χ 1 φ := by
  let g := QuadraticBoundedSynthesis.profileMap (test φ)
  have hs : Function.support (OriginalIncompleteEisenstein.heightTest φ) ⊆
      Icc (PositiveComplexL2Tests.lower g) (PositiveComplexL2Tests.upper g) := by
    rw [← profile_test φ]
    exact PositiveComplexL2Tests.support_bounds g
  rw [InfinityIncompleteSeries.value_eq_poincare χ φ (PositiveComplexL2Tests.lower_pos g) hs]
  apply Lp.ext
  refine (PositivePoincareLinear.value_ae χ g).trans ?_
  have he : g.val = OriginalIncompleteEisenstein.heightTest φ := profile_test φ
  rw [he]
  exact (PoincareDomainL2.value_ae χ 0 _ _ _ _).symm

include hχ in
/-- The real synthesis test is precisely the original incomplete series minus its true constant projection. -/
lemma synthesis_logTest (φ : PositiveTestSpace.space) :
    QuadraticBoundedSynthesis.synthesis χ ((logTest φ).toLp 2 volume) =
      OriginalIncompleteEisenstein.value χ 1 φ -
        QuadraticConstantProjection.projection q (OriginalIncompleteEisenstein.value χ 1 φ) := by
  rw [← test_toLp, QuadraticBoundedSynthesis.synthesis_test χ hχ,
    ← QuadraticBoundedSynthesis.testMap_eq χ hχ]
  change PositivePoincareLinear.value χ (QuadraticBoundedSynthesis.profileMap (test φ)) -
    QuadraticConstantProjection.projection q
      (PositivePoincareLinear.value χ (QuadraticBoundedSynthesis.profileMap (test φ))) = _
  rw [poincare_test]

include hχ in
/-- Orthogonality, rather than support, removes the constant correction from the actual weak pairing. -/
lemma inner_logTest (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0)
    (φ : PositiveTestSpace.space) :
    inner ℂ (QuadraticChannelAdjoint.restriction χ F) ((logTest φ).toLp 2 volume) =
      inner ℂ F (OriginalIncompleteEisenstein.value χ 1 φ) := by
  rw [QuadraticChannelAdjoint.inner_restriction, synthesis_logTest χ hχ, inner_sub_right,
    QuadraticPoincareConstant.inner_projection_right F _ hF, sub_zero]

end DirichletWeylBound.QuadraticChannelLogTests
