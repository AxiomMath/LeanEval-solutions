module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralFiniteUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCompactCorrection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.SpectralStationaryAmplitude
open TriplePhaseGeometry TriplePhaseStationaryAmplitude StationaryCorrectionOperator

/-- One genuine spectral correction, including its exact inverse-argument coefficient. -/
def input {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T Y₁ Y₂ s X : ℝ) (u : Vector) : ℂ :=
  CoshSpectralOperator.coefficient s X k*CoshSpectralSpatialCoefficients.correction χ k T Y₁ Y₂ u

theorem contDiff_input {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) : ContDiff ℝ ∞ (input χ k T Y₁ Y₂ s X) :=
  contDiff_const.mul (CoshSpectralSpatialCoefficients.contDiff_correction χ k hT hY₁ hY₂)

theorem support_input {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T Y₁ Y₂ s X : ℝ) :
    Function.support (input χ k T Y₁ Y₂ s X) ⊆ sourceBox := by
  intro u hu
  have hp : DyadicRescale.profile u≠0 := by
    intro hz
    apply hu
    simp [input,CoshSpectralSpatialCoefficients.correction,CoshSpectralSpatialCoefficients.unit,CoshSpatialUnit.multiplier,hz]
  exact fun i => RescaledMinusJets.profile_support hp i

/-- The spectral power T^(2k) is absorbed once, before all moving-stationary-point derivatives. -/
theorem exists_input_bound (k N : ℕ) : ∃ B : ℝ, 0<B ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X →
      ∀ j≤N, ∀ u, ‖iteratedFDeriv ℝ j (input χ k T Y₁ Y₂ s X) u‖≤B := by
  obtain ⟨B,hB,hb⟩ := CoshSpectralSpatialCoefficients.exists_correction_bound k N
  refine ⟨B,hB,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX j hj u
  change ‖iteratedFDeriv ℝ j (fun u => CoshSpectralOperator.coefficient s X k •
    CoshSpectralSpatialCoefficients.correction χ k T Y₁ Y₂ u) u‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((CoshSpectralSpatialCoefficients.contDiff_correction χ k hT hY₁ hY₂).contDiffAt.of_le (by simp)),norm_smul]
  calc
    _ ≤ ‖CoshSpectralOperator.coefficient s X k‖*(B*T^(2*k)) :=
      mul_le_mul_of_nonneg_left (hb χ T Y₁ Y₂ hT hY₁ hY₂ j hj u) (norm_nonneg _)
    _ = B*(‖CoshSpectralOperator.coefficient s X k‖*T^(2*k)) := by ring
    _ ≤ B*1 := mul_le_mul_of_nonneg_left (CoshSpectralFiniteUnit.absorb hs hT hX k) hB.le
    _ = B := mul_one B

/-- A spatial stationary correction of a spectral correction; the two orders are independent. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (k J : ℕ) (T Y₁ Y₂ s X : ℝ) : Param → ℂ :=
  raw s J (input χ k T Y₁ Y₂ s X)

theorem contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (k J : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) :
    ContDiff ℝ ∞ (amplitude χ k J T Y₁ Y₂ s X) :=
  contDiff_raw (contDiff_input χ k hT hY₁ hY₂ s X) s J

/-- Uniform full frequency-parameter jets of the actual two-order correction on any fixed compact set. -/
theorem exists_amplitude_bound {K : Set Param} (hK : IsCompact K) (k J N : ℕ) : ∃ B : ℝ, 0<B ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X →
      ∀ j≤N, ∀ a∈K, ‖iteratedFDeriv ℝ j (amplitude χ k J T Y₁ Y₂ s X) a‖≤B := by
  obtain ⟨D,hD,hd⟩ := StationaryCompactCorrection.exists_raw_bound hK J N
  obtain ⟨B,hB,hb⟩ := exists_input_bound k (N+2*J)
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX j hj a ha
  exact hd _ (contDiff_input χ k hT hY₁ hY₂ s X) B hB.le
    (hb χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX) s hs j hj a ha

end DirichletWeylBound.SpectralStationaryAmplitude
