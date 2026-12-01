module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortEuclideanJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortMixedStationary
open TriplePhaseStationaryGaussian TriplePhaseStationaryJets AdmissibleShortEuclideanJets

/-- The actual localized spatial Gaussian integral of the NEWshort transformed amplitude. -/
def integral {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ) (u : ℝ) (a : Param) : ℂ :=
  TriplePhaseParameterJets.family s (amplitude χ T Δ Y₁ Y₂ v) u a

/-- Exact identification with the original NEWshort cubic integral after its true stationary phase is removed. -/
theorem integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (v s u : ℝ) (a : Param) :
    integral χ T Δ Y₁ Y₂ v s u a = (StationaryFrequencyCutoff.theta (parameters a) : ℂ) *
      AdmissibleShortNormalizedJets.normalized χ T Δ Y₁ Y₂ v s (parameters a) u := by
  by_cases ht : StationaryFrequencyCutoff.theta (parameters a) = 0
  · simp [integral, TriplePhaseParameterJets.family, amplitude, geometry,
      AdmissibleShortLocalizedJets.localized, ht]
  · have ha : parameters a ∈ TriplePhaseStationaryAmplitude.parameterBox :=
      StationaryFrequencyCutoff.support_theta ht
    have hf := AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v
    have hs := AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v
    change integral χ T Δ Y₁ Y₂ v s u a = (StationaryFrequencyCutoff.theta (parameters a) : ℂ) *
      TriplePhaseNormalizedLogJets.normalized s (parameters a)
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) u
    rw [TriplePhaseNormalizedLogJets.normalized_eq s ha hf hs]
    unfold integral TriplePhaseParameterJets.family TriplePhaseGaussianLogJets.spatial
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change TriplePhaseParameterJets.phase s u z *
      ((StationaryFrequencyCutoff.theta (parameters a) : ℂ) *
        TriplePhaseStationaryAmplitude.transformed (parameters a) (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) z) =
      (StationaryFrequencyCutoff.theta (parameters a) : ℂ) *
        (TriplePhaseStationaryAmplitude.transformed (parameters a) (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) z *
          TriplePhaseParameterJets.phase s u z)
    ring

/-- Full actual NEWshort mixed stationary jets retain X^(-3/2), uniformly in the cosh spectral variable. -/
theorem exists_bound (n j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v s : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → s^2=1 →
      ∀ a : Param, ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ j (fun u => iteratedFDeriv ℝ n (integral χ T Δ Y₁ Y₂ v s u) a) (Real.log X)‖ ≤
        C*X^(-3/2 : ℝ) := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseJointJetBound.exists_bound (d := 3) j
  obtain ⟨B,hB,hamp⟩ := AdmissibleShortEuclideanJets.exists_joint_bound (n+(2*j+4))
  refine ⟨C*(volume commonSupport).toReal*B+1,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v s hΔ hDT hY₁ hY₂ hs a X hX
  have h := hb s hs (amplitude χ T Δ Y₁ Y₂ v) (contDiff_amplitude χ hΔ hDT hY₁ hY₂ v)
    parameterBox commonSupport compact_parameterBox compact_commonSupport (zero_outside χ T Δ Y₁ Y₂ v)
    n a B hB.le (fun k hk z _ => hamp χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ (n+k) (by omega) (a,z)) X hX
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)

end DirichletWeylBound.AdmissibleShortMixedStationary
