module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedIncompleteLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticLogarithmicChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierLogLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLogFourierTests
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open NormalizedIncompleteLaplacian OriginalIncompleteLaplacian
open NonquadraticLogarithmicChannel
open scoped FourierTransform
variable {q : ℕ} [NeZero q]

/-- The actual logarithmic profile of an original smooth incomplete-series test, as a Schwartz map. -/
def logTest (φ : PositiveTestSpace.space) : SchwartzMap ℝ ℂ :=
  (LogarithmicL2Tests.compact_lift (profile φ)).toSchwartzMap
    (LogarithmicL2Tests.contDiff_lift (smooth_profile φ))

lemma logTest_apply (φ : PositiveTestSpace.space) (r : ℝ) :
    logTest φ r=MellinLogLaplacian.lift (profile φ).val r := rfl

lemma logTest_toLp (φ : PositiveTestSpace.space) :
    (logTest φ).toLp 2 volume=LogarithmicL2Unitary.equiv (PositiveComplexL2Tests.toLp (profile φ)) := by
  rw [LogarithmicL2Tests.class_eq]
  rfl

/-- The test's actual log-channel vector is the original full-group incomplete Eisenstein series. -/
lemma channel_logTest (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) (φ : PositiveTestSpace.space) :
    channel χ hχ ((logTest φ).toLp 2 volume)=OriginalIncompleteEisenstein.value χ 1 φ := by
  rw [logTest_toLp,channel_test,← NonquadraticEisensteinEmbedding.embedding_toLp χ hχ]
  exact embedding_profile χ hχ φ

lemma logTest_lapTest (φ : PositiveTestSpace.space) :
    logTest (lapTest φ)=FourierLogLaplacian.lap (logTest φ) := by
  ext r
  rw [FourierLogLaplacian.lap_apply]
  exact log_profile_lapTest φ r

/-- Genuine Fourier multiplier of the actual original incomplete-series Laplacian test. -/
theorem fourier_logTest_lapTest (φ : PositiveTestSpace.space) (t : ℝ) :
    (𝓕 (logTest (lapTest φ))) t=
      ((1/4:ℂ)+(2*(Real.pi:ℂ)*(t:ℂ))^2)*(𝓕 (logTest φ)) t := by
  rw [logTest_lapTest]
  exact FourierLogLaplacian.fourier_lap (logTest φ) t

/-- Actual original unbounded-domain identity with the true Schwartz scalar operator. -/
theorem laplacian_channel_logTest (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (φ : PositiveTestSpace.space) :
    ∃hd : channel χ hχ ((logTest φ).toLp 2 volume) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨channel χ hχ ((logTest φ).toLp 2 volume),hd⟩=
      channel χ hχ ((FourierLogLaplacian.lap (logTest φ)).toLp 2 volume) := by
  rw [← logTest_lapTest]
  simp only [channel_logTest χ hχ]
  exact laplacian_value χ 1 (InfinityIncompleteSeries.singular_one χ) φ

end DirichletWeylBound.OriginalLogFourierTests
