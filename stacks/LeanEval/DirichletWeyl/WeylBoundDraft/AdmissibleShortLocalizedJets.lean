module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortNormalizedJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactParameterJetMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLocalizedJets
open TriplePhaseGeometry TriplePhaseStationaryAmplitude TriplePhaseStationaryJets

/-- The genuine fixed stationary-frequency partition times the actual NEWshort Jacobian amplitude. -/
def localized {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) (p : Config) : ℂ :=
  (StationaryFrequencyCutoff.theta p.1 : ℂ) * AdmissibleShortNormalizedJets.joint χ T Δ Y₁ Y₂ v p

lemma contDiff_localized {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (v : ℝ) :
    ContDiff ℝ ∞ (localized χ T Δ Y₁ Y₂ v) :=
  (Complex.ofRealCLM.contDiff.comp (StationaryFrequencyCutoff.contDiff_theta.comp contDiff_fst)).mul
    (StationaryCorrectionOperator.contDiff_joint (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v))

lemma support_localized {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ) :
    Function.support (localized χ T Δ Y₁ Y₂ v) ⊆ parameterBox ×ˢ commonSupport := by
  intro p hp
  have ht : StationaryFrequencyCutoff.theta p.1 ≠ 0 := by
    intro he
    exact hp (by simp [localized, he])
  have ha : p.1 ∈ parameterBox := StationaryFrequencyCutoff.support_theta ht
  refine ⟨ha,?_⟩
  apply support_transformed_subset ha (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v)
  intro he
  exact hp (by simp [localized, AdmissibleShortNormalizedJets.joint, StationaryCorrectionOperator.joint, he])

lemma spatial_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ)
    (a : Param) (z : Vector) (hz : z ∉ commonSupport) : localized χ T Δ Y₁ Y₂ v (a,z) = 0 := by
  by_contra hn
  exact hz ((support_localized χ T Δ Y₁ Y₂ v hn).2)

/-- All full mixed parameter-spatial derivatives of the localized actual amplitude are uniformly bounded. -/
theorem exists_joint_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ →
      ∀ j ≤ N, ∀ p : Config, ‖iteratedFDeriv ℝ j (localized χ T Δ Y₁ Y₂ v) p‖ ≤ C := by
  let K : Set Config := parameterBox ×ˢ commonSupport
  have hK : IsCompact K := compact_parameterBox.prod compact_commonSupport
  have htheta : ContDiff ℝ ∞ (fun p : Config => (StationaryFrequencyCutoff.theta p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (StationaryFrequencyCutoff.contDiff_theta.comp contDiff_fst)
  obtain ⟨A,hA,hAb⟩ := CompactJetBounds.exists_jet_bound htheta hK N
  obtain ⟨B,hB,hBb⟩ := AdmissibleShortNormalizedJets.exists_joint_bound hK N
  refine ⟨2^N*A*B,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ j hj p
  by_cases hp : p ∈ K
  · have hF : ContDiff ℝ ∞ (AdmissibleShortNormalizedJets.joint χ T Δ Y₁ Y₂ v) :=
      StationaryCorrectionOperator.contDiff_joint (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    have h := FourierProfileCalculus.mul_jet_bound htheta hF (by linarith : 0 ≤ A) hB.le zero_le_one j p
      (fun i hi => by simpa using hAb i (hi.trans hj) p hp)
      (fun i hi => by simpa using hBb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ i (hi.trans hj) p hp)
    simp only [one_pow, mul_one] at h
    exact h.trans (by gcongr; norm_num)
  · have he : iteratedFDeriv ℝ j (localized χ T Δ Y₁ Y₂ v) p = 0 := by
      by_contra hn
      exact hp ((closure_minimal (support_localized χ T Δ Y₁ Y₂ v) hK.isClosed)
        (support_iteratedFDeriv_subset j hn))
    rw [he, norm_zero]
    positivity

/-- True mixed L1 masses of the NEWshort stationary chart are bounded uniformly before spectral integration. -/
theorem exists_mass_bound (n j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < Y₁ → 0 < Y₂ → ∀ a : Param,
      CompactParameterJetMass.mass (localized χ T Δ Y₁ Y₂ v) n j a ≤ C := by
  obtain ⟨B,hB,hb⟩ := exists_joint_bound (n+j)
  refine ⟨(volume commonSupport).toReal*B+1,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ a
  have h := CompactParameterJetMass.mass_le (contDiff_localized χ hΔ hDT hY₁ hY₂ v)
    compact_commonSupport (spatial_zero χ T Δ Y₁ Y₂ v) n j a B
    (fun z _ => hb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ (n+j) le_rfl (a,z))
  exact h.trans (by linarith)

end DirichletWeylBound.AdmissibleShortLocalizedJets
