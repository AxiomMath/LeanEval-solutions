module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLocalizedUnit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.SpectralStationaryUnit
open RescaledFourierProfile
open StationaryCorrectionProfile (parameters contDiff_joint_parameters contDiff_parameters)

/-- Spectral order k and spatial order J are separate. The extra physical modulus power is r^k. -/
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ) (k J : ℕ)
    (b : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  StationaryLocalizedUnit.window (J+k) b z*SpectralStationaryAmplitude.amplitude χ k J T Y₁ Y₂ s X (parameters b z)

theorem contDiff_correction {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) (k J : ℕ) (b : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (correction χ T Y₁ Y₂ s X k J b) :=
  (StationaryLocalizedUnit.contDiff_window (J+k) b).mul
    ((SpectralStationaryAmplitude.contDiff_amplitude χ k J hT hY₁ hY₂ s X).comp (contDiff_parameters b))

theorem support_correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ) (k J : ℕ) (b : Fin 3 → ℝ) :
    Function.support (correction χ T Y₁ Y₂ s X k J b) ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply DyadicFourierCutoff.support_window
  intro he
  exact hz (by simp [correction,StationaryLocalizedUnit.window,StationaryCorrectionProfile.window,he])

/-- All true four-dimensional mixed jets remain bounded uniformly in T under X>=T². -/
theorem exists_correction_bound (k J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X → ∀ b ∈ StationaryLocalizedGeometry.centerBox,
      ∀ j≤N, ∀ z : FourSpace, ‖iteratedFDeriv ℝ j (correction χ T Y₁ Y₂ s X k J b) z‖≤K := by
  obtain ⟨A,hA,hAb⟩ := FourierProfileGeometry.exists_partial_bound (StationaryLocalizedUnit.contDiff_joint_window (J+k))
    FourierProfileGeometry.compact_box (isCompact_Icc : IsCompact StationaryLocalizedGeometry.centerBox) N
  obtain ⟨D,hD,hDb⟩ := FourierProfileGeometry.exists_partial_bound contDiff_joint_parameters
    FourierProfileGeometry.compact_box (isCompact_Icc : IsCompact StationaryLocalizedGeometry.centerBox) N
  obtain ⟨B,hB,hBb⟩ := SpectralStationaryAmplitude.exists_amplitude_bound (isCompact_Icc : IsCompact StationaryLocalizedGeometry.amplitudeBox) k J N
  let E := (N.factorial : ℝ)*B*D^N
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨2^N*A*E,by positivity,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX b hb
  apply CompactJetBounds.jet_bound_global FourierProfileGeometry.compact_box.isClosed
    (support_correction χ T Y₁ Y₂ s X k J b) (by positivity) N
  intro j hj z hz
  have hf := SpectralStationaryAmplitude.contDiff_amplitude χ k J hT hY₁ hY₂ s X
  have hc (l : ℕ) (hl : l≤N) :
      ‖iteratedFDeriv ℝ l (fun z => SpectralStationaryAmplitude.amplitude χ k J T Y₁ Y₂ s X (parameters b z)) z‖≤E := by
    have h := norm_iteratedFDeriv_comp_le hf (contDiff_parameters b) (n := l) (by simp) z
      (C := B) (D := D) (fun i hi => hBb χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX i (hi.trans hl) _ (StationaryLocalizedGeometry.parameters_mem hb hz))
      (fun i hi hik => (hDb i (hik.trans hl) b hb z hz).trans (by simpa using pow_le_pow_right₀ hD hi))
    exact h.trans (by dsimp [E];gcongr)
  have h := FourierProfileCalculus.mul_jet_bound (StationaryLocalizedUnit.contDiff_window (J+k) b) (hf.comp (contDiff_parameters b))
    (A := A) (by linarith) hE.le (S := 1) zero_le_one j z
    (fun i hi => by simpa using hAb i (hi.trans hj) b hb z hz)
    (fun i hi => by simpa only [Function.comp_def,one_pow,mul_one] using hc i (hi.trans hj))
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

/-- Every spectral correction is retained at this spatial stationary order. -/
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ) (R J : ℕ)
    (b : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  ∑ k∈Finset.range R, correction χ T Y₁ Y₂ s X k J b z

theorem contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) (R J : ℕ) (b : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (unit χ T Y₁ Y₂ s X R J b) :=
  ContDiff.sum (fun k _ => contDiff_correction χ hT hY₁ hY₂ s X k J b)

theorem support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ) (R J : ℕ) (b : Fin 3 → ℝ) :
    Function.support (unit χ T Y₁ Y₂ s X R J b) ⊆ FourierProfileGeometry.box := by
  intro z hz
  by_contra hb
  exact hz (Finset.sum_eq_zero (fun k _ => not_not.mp (fun hn => hb (support_correction χ T Y₁ Y₂ s X k J b hn))))

theorem exists_unit_bound (R J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X → ∀ b∈StationaryLocalizedGeometry.centerBox,
      ∀ j≤N, ∀ z : FourSpace, ‖iteratedFDeriv ℝ j (unit χ T Y₁ Y₂ s X R J b) z‖≤K := by
  choose K hK hb using (fun k => exists_correction_bound k J N)
  refine ⟨(∑ k∈Finset.range R,K k)+1,by
    have : 0≤∑ k∈Finset.range R,K k := Finset.sum_nonneg (fun k _ => (hK k).le)
    positivity,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX b hbb j hj z
  unfold unit
  rw [iteratedFDeriv_fun_sum_apply (fun k _ => (contDiff_correction χ hT hY₁ hY₂ s X k J b).contDiffAt.of_le (by simp))]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => hb k χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX b hbb j hj z)).trans (by linarith))

end DirichletWeylBound.SpectralStationaryUnit
