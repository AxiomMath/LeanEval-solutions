module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionLinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralModulusProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.SpectralStationaryIdentity
open RescaledFourierProfile StationaryCorrectionOperator

lemma input_div {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) (T Y₁ Y₂ s X r : ℝ) :
    SpectralStationaryAmplitude.input χ k T Y₁ Y₂ s (X/r)=
      fun u => (r : ℂ)^k*SpectralStationaryAmplitude.input χ k T Y₁ Y₂ s X u := by
  funext u
  rw [SpectralStationaryAmplitude.input,CoshSpectralModulusProfile.coefficient_div]
  unfold SpectralStationaryAmplitude.input
  ring

lemma amplitude_div {q : ℕ} (χ : DirichletCharacter ℂ q) (k J : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X r : ℝ) (a : TriplePhaseStationaryAmplitude.Param) :
    SpectralStationaryAmplitude.amplitude χ k J T Y₁ Y₂ s (X/r) a=
      (r : ℂ)^k*SpectralStationaryAmplitude.amplitude χ k J T Y₁ Y₂ s X a := by
  unfold SpectralStationaryAmplitude.amplitude
  rw [input_div,raw_const_mul (SpectralStationaryAmplitude.contDiff_input χ k hT hY₁ hY₂ s X)]

lemma raw_finite_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (R J : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) (a : TriplePhaseStationaryAmplitude.Param) :
    raw s J (CoshSpectralFiniteUnit.unit χ R T Y₁ Y₂ s X) a=
      ∑k∈Finset.range R,SpectralStationaryAmplitude.amplitude χ k J T Y₁ Y₂ s X a := by
  exact congrFun (StationaryCorrectionLinear.raw_sum (Finset.range R)
    (fun k => SpectralStationaryAmplitude.input χ k T Y₁ Y₂ s X)
    (fun k _ => SpectralStationaryAmplitude.contDiff_input χ k hT hY₁ hY₂ s X) s J) a

lemma window_add (J k : ℕ) (b : Fin 3 → ℝ) (z : FourSpace) :
    StationaryLocalizedUnit.window (J+k) b z=StationaryLocalizedUnit.window J b z*(z 3 : ℂ)^k := by
  unfold StationaryLocalizedUnit.window StationaryCorrectionProfile.window
  rw [show 2+(J+k)=(2+J)+k by omega,pow_add]
  ring

/-- Exact identity of the two independent orders, with all modulus powers and spectral coefficients. -/
theorem unit_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (R J : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) (b : Fin 3 → ℝ) (z : FourSpace) :
    SpectralStationaryUnit.unit χ T Y₁ Y₂ s X R J b z=
      StationaryLocalizedUnit.window J b z*
        raw s J (CoshSpectralFiniteUnit.unit χ R T Y₁ Y₂ s (X/z 3)) (StationaryCorrectionProfile.parameters b z) := by
  rw [raw_finite_unit χ R J hT hY₁ hY₂,Finset.mul_sum]
  unfold SpectralStationaryUnit.unit
  apply Finset.sum_congr rfl
  intro k _
  rw [SpectralStationaryUnit.correction,window_add,amplitude_div χ k J hT hY₁ hY₂]
  ring

lemma prefactor_mul (J : ℕ) (T : ℝ) {C r : ℝ} (hC : 0<C) (hr : 0<r) (n : DyadicSeries.Scale) :
    StationaryCorrectionPhysical.prefactor J T (C*r) n=
      StationaryCorrectionPhysical.prefactor J T C n*(r : ℂ)^(2+J) := by
  unfold StationaryCorrectionPhysical.prefactor
  rw [StationaryCorrectionScalar.rescale J (TriplePhaseStationaryDyadic.heightScale_pos n) hC hr]
  push_cast
  ring

/-- The new normalized correction is exactly theta times the true phase-removed two-order coefficient. -/
lemma correction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R J : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (z : FourSpace) :
    SpectralStationaryPhysical.correction χ T d C s n ε M R J z=
      (StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (StationaryCorrectionPhysical.parameters s n ε M) z) : ℂ)*
      (DyadicFourierCutoff.window z : ℂ)*SpectralStationaryExpansion.bare R J χ T d (C*z 3) s n
        (StationaryLeadingPhysical.frequencies ε M z) := by
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  rw [SpectralStationaryPhysical.correction,unit_eq χ R J hT hY₁ hY₂]
  by_cases hz : DyadicFourierCutoff.window z=0
  · simp [StationaryLocalizedUnit.window,StationaryCorrectionProfile.window,hz]
  have hr : 0<z 3 := lt_of_lt_of_le (by norm_num) (DyadicFourierCutoff.support_window hz 3).1
  unfold SpectralStationaryExpansion.bare
  rw [prefactor_mul J T hC hr,StationaryCorrectionPhysical.frequency_parameters]
  have he : NormalizedMinusEstimate.argumentScale n (C*z 3)=NormalizedMinusEstimate.argumentScale n C/z 3 := by
    unfold NormalizedMinusEstimate.argumentScale
    ring
  rw [he]
  unfold StationaryLocalizedUnit.window StationaryCorrectionProfile.window
  ring

/-- Exact full two-order profile, including its true cubic phase and every transition-frequency term. -/
lemma profile_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R P : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (z : FourSpace) :
    SpectralStationaryPhysical.profile χ T d C s n ε M R P z=
      (StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (StationaryCorrectionPhysical.parameters s n ε M) z) : ℂ)*
      (DyadicFourierCutoff.window z : ℂ)*
      SpectralStationaryExpansion.globalMain R P χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z)*
      Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
        (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ)) := by
  unfold SpectralStationaryPhysical.profile
  simp_rw [correction_eq χ T d C s n ε M R _ hT hd hC z]
  unfold SpectralStationaryExpansion.globalMain
  have he : Complex.exp (-I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))*
      Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))=1 := by
    rw [← Complex.exp_add];simp
  rw [← Finset.mul_sum]
  linear_combination -((StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (StationaryCorrectionPhysical.parameters s n ε M) z) : ℂ)*
    (DyadicFourierCutoff.window z : ℂ)*∑J∈Finset.range P,SpectralStationaryExpansion.bare R J χ T d (C*z 3) s n
      (StationaryLeadingPhysical.frequencies ε M z))*he

/-- Exact dilation of the new physical profile, with actual c=q*r and every selected coefficient. -/
lemma dilate_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R P : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (hM : ∀i,M i≠0) :
    MellinScaling.dilate (physicalScales q M C) (SpectralStationaryPhysical.profile χ T d C s n ε M R P)=fun x =>
      (StationaryFrequencyCutoff.theta (TriplePhaseStationaryDyadic.frequencyParameters s n (fun i => ε i*x i.castSucc)) : ℂ)*
      (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) x) : ℂ)*
      ∑J∈Finset.range P,SpectralStationaryExpansion.bare R J χ T d ((q : ℝ)*x 3) s n (fun i => ε i*x i.castSucc) := by
  funext x
  unfold MellinScaling.dilate SpectralStationaryPhysical.profile
  simp_rw [correction_eq χ T d C s n ε M R _ hT hd hC]
  rw [← Finset.mul_sum,StationaryLocalizedPhysical.dilate_parameters s n ε M hM C x]
  have hf : StationaryLeadingPhysical.frequencies ε M (MellinScaling.scalePoint (physicalScales q M C) x)=
      fun i => ε i*x i.castSucc := by
    funext i
    simp only [StationaryLeadingPhysical.frequencies,MellinScaling.scalePoint,physicalScales,Fin.lastCases_castSucc]
    change ε i*M i*(x i.castSucc/M i)=_
    field_simp [hM i]
  have hc : C*(MellinScaling.scalePoint (physicalScales q M C) x) 3=(q : ℝ)*x 3 := by
    change C*(x 3/(C/(q : ℝ)))=_
    field_simp [hC.ne',Nat.cast_ne_zero.mpr (NeZero.ne q)]
  rw [hf,hc]

end DirichletWeylBound.SpectralStationaryIdentity
