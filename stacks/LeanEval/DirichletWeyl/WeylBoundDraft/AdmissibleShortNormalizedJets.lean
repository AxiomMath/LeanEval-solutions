module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseNormalizedLogJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialUniformJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortNormalizedJets
open TriplePhaseGeometry TriplePhaseStationaryAmplitude

/-- The exact phase-cancelled integral with the literal corrected short-test amplitude. -/
def normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ) (a : Param) : ℝ → ℂ :=
  TriplePhaseNormalizedLogJets.normalized s a
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

/-- Every logarithmic scale jet of the actual NEWshort normalized spatial integral has sharp Gaussian decay. -/
theorem exists_normalized_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → s^2=1 →
      ∀ a ∈ parameterBox, ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ n (normalized χ T Δ Y₁ Y₂ v s a) (Real.log X)‖ ≤ C*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseNormalizedLogJets.exists_normalized_jet_bound n
  obtain ⟨B,hB,hamp⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound (2*n+4)
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro q χ T Δ Y₁ Y₂ v s hΔ hDT hY₁ hY₂ hs a ha X hX
  exact hb s hs a ha _ (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v) B hB.le
    (hamp χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂) X hX

/-- The genuine joint Jacobian amplitude after the nonlinear stationary chart. -/
def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) : Config → ℂ :=
  StationaryCorrectionOperator.joint (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

/-- Actual mixed chart derivatives of every order, uniformly in the short-spectral variable. -/
theorem exists_joint_bound {K : Set Config} (hK : IsCompact K) (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ →
      ∀ j ≤ N, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (joint χ T Δ Y₁ Y₂ v) p‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := StationaryCorrectionAmplitude.exists_joint_bound hK N
  obtain ⟨B,hB,hamp⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound N
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ j hj p hp
  exact hb _ (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v) B hB.le
    (hamp χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂) j hj p hp

/-- Actual finite spatial stationary correction coefficient of the NEWshort amplitude. -/
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ) (J : ℕ) : Param → ℂ :=
  StationaryCorrectionOperator.raw s J (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

/-- Every moving-parameter derivative of a true NEWshort stationary correction is uniformly bounded. -/
theorem exists_correction_bound (J N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → |s| ≤ 1 →
      ∀ j ≤ N, ∀ a ∈ parameterBox, ‖iteratedFDeriv ℝ j (correction χ T Δ Y₁ Y₂ v s J) a‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := StationaryCorrectionAmplitude.exists_raw_bound J N
  obtain ⟨B,hB,hamp⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound (N+2*J)
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro q χ T Δ Y₁ Y₂ v s hΔ hDT hY₁ hY₂ hs j hj a ha
  exact hb _ (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v) B hB.le
    (hamp χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂) s hs j hj a ha

end DirichletWeylBound.AdmissibleShortNormalizedJets
