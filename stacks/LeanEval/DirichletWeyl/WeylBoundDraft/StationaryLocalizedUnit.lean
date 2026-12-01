module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLocalizedGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCompactCorrection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryLocalizedUnit
open RescaledFourierProfile
open StationaryCorrectionProfile (parameters contDiff_joint_parameters contDiff_parameters)

/-- The genuine actual-frequency localization, including the modulus power of the Jth coefficient. -/
def window (J : ℕ) (b : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  (StationaryFrequencyCutoff.theta (parameters b z) : ℂ)*StationaryCorrectionProfile.window J z

lemma contDiff_joint_window (J : ℕ) :
    ContDiff ℝ ∞ (fun p : FourSpace × (Fin 3 → ℝ) => window J p.2 p.1) :=
  (Complex.ofRealCLM.contDiff.comp (StationaryFrequencyCutoff.contDiff_theta.comp contDiff_joint_parameters)).mul
    ((StationaryCorrectionProfile.contDiff_window J).comp contDiff_fst)

lemma contDiff_window (J : ℕ) (b : Fin 3 → ℝ) : ContDiff ℝ ∞ (window J b) :=
  (Complex.ofRealCLM.contDiff.comp (StationaryFrequencyCutoff.contDiff_theta.comp (contDiff_parameters b))).mul
    (StationaryCorrectionProfile.contDiff_window J)

def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  window J b z*StationaryCorrectionAmplitude.amplitude χ T Y₁ Y₂ s J (parameters b z)

lemma unit_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) (z : FourSpace) :
    unit χ T Y₁ Y₂ s J b z=(StationaryFrequencyCutoff.theta (parameters b z) : ℂ)*StationaryCorrectionProfile.unit χ T Y₁ Y₂ s J b z := by
  unfold unit window StationaryCorrectionProfile.unit
  ring

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (unit χ T Y₁ Y₂ s J b) :=
  (contDiff_window J b).mul ((StationaryCorrectionAmplitude.contDiff_amplitude χ hT hY₁ hY₂ s J).comp (contDiff_parameters b))

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ) (J : ℕ) (b : Fin 3 → ℝ) :
    Function.support (unit χ T Y₁ Y₂ s J b) ⊆ FourierProfileGeometry.box := by
  intro z hz
  rw [Function.mem_support,unit_eq] at hz
  exact StationaryCorrectionProfile.support_unit χ T Y₁ Y₂ s J b (mul_ne_zero_iff.mp hz).2

/-- Genuine finite rescaled4D correction derivatives; all physical powers have been factored out exactly. -/
theorem exists_unit_bound (J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → ∀ b ∈ StationaryLocalizedGeometry.centerBox,
      ∀ j≤N, ∀ z : FourSpace, ‖iteratedFDeriv ℝ j (unit χ T Y₁ Y₂ s J b) z‖≤K := by
  obtain ⟨A,hA,hAb⟩ := FourierProfileGeometry.exists_partial_bound (contDiff_joint_window J)
    FourierProfileGeometry.compact_box (isCompact_Icc : IsCompact StationaryLocalizedGeometry.centerBox) N
  obtain ⟨D,hD,hDb⟩ := FourierProfileGeometry.exists_partial_bound contDiff_joint_parameters
    FourierProfileGeometry.compact_box (isCompact_Icc : IsCompact StationaryLocalizedGeometry.centerBox) N
  obtain ⟨B,hB,hBb⟩ := StationaryCompactCorrection.exists_amplitude_bound (isCompact_Icc : IsCompact StationaryLocalizedGeometry.amplitudeBox) J N
  let E := (N.factorial : ℝ)*B*D^N
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨2^N*A*E,by positivity,?_⟩
  intro q χ T Y₁ Y₂ s hT hY₁ hY₂ hs b hb
  apply CompactJetBounds.jet_bound_global FourierProfileGeometry.compact_box.isClosed
    (support_unit χ T Y₁ Y₂ s J b) (by positivity) N
  intro j hj z hz
  have hf := StationaryCorrectionAmplitude.contDiff_amplitude χ hT hY₁ hY₂ s J
  have hc (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun z => StationaryCorrectionAmplitude.amplitude χ T Y₁ Y₂ s J (parameters b z)) z‖≤E := by
    have h := norm_iteratedFDeriv_comp_le hf (contDiff_parameters b) (n := k) (by simp) z
      (C := B) (D := D) (fun i hi => hBb χ T Y₁ Y₂ s hT hY₁ hY₂ hs i (hi.trans hk) _ (StationaryLocalizedGeometry.parameters_mem hb hz))
      (fun i hi hik => (hDb i (hik.trans hk) b hb z hz).trans (by simpa using pow_le_pow_right₀ hD hi))
    exact h.trans (by dsimp [E];gcongr)
  have h := FourierProfileCalculus.mul_jet_bound (contDiff_window J b) (hf.comp (contDiff_parameters b))
    (A := A) (by linarith) hE.le (S := 1) zero_le_one j z
    (fun i hi => by simpa using hAb i (hi.trans hj) b hb z hz)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hc i (hi.trans hj))
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

end DirichletWeylBound.StationaryLocalizedUnit
