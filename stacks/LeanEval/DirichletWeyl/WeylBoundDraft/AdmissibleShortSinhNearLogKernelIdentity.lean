module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLogKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLogKernelIdentity
open Complex Real Set MeasureTheory ProductMellin
open AdmissibleShortSinhNearLogKernel SinhNearLogPhaseIdentity

/-- Exact agreement of the smooth spatial extension with the original compensated
nearzero integrand at every spatial point, including points where the original cutoff vanishes. -/
lemma kernel_original {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (hR : 0<R)
    (s c : ℝ) (m : Fin 3→ℝ) (p : SinhNearLogPhase.Chart) (u : Spatial) :
    kernel χ T Δ Y₁ Y₂ s X R c m (p,u)=
      cubic c p.1*(Complex.exp ((I*((2*Real.pi:ℝ):ℂ))*
        ((TriplePhaseGeometry.phase (s*(X*Real.exp (p.1 3)*
          Real.sinh ((R/(X*Real.exp (p.1 3)))*p.2))) (frequency m p.1) u:ℝ):ℂ))*
        AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ ((R/(X*Real.exp (p.1 3)))*p.2) u) := by
  by_cases hu : DyadicRescale.profile u=0
  · simp only [kernel,AdmissibleShortSpatialAmplitude.amplitude,hu,Complex.ofReal_zero,zero_mul,mul_zero]
  · have h1 : 0<Y₁*RescaledMinusJets.coord 0 u := mul_pos hY₁ (RescaledMinusJets.coord_pos _ _)
    have h2 : 0<Y₂*(RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u) := mul_pos hY₂
      (mul_pos (RescaledMinusJets.coord_pos _ _) (RescaledMinusJets.coord_pos _ _))
    have he : AdmissibleShortSinhNearJointAmplitude.amplitude χ 0 0 T Δ Y₁ Y₂ X R (p,u)=
        AdmissibleShortCoshAmplitude.amplitude χ T Δ
          (Y₁*RescaledMinusJets.coord 0 u) (Y₂*(RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u))
          ((R/(X*Real.exp (p.1 3)))*p.2) := by
      rw [AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT h1 h2]
      unfold AdmissibleShortSinhNearJointAmplitude.amplitude AdmissibleShortSinhNearLogAmplitude.amplitude
      congr 1
      unfold AdmissibleShortSinhNearLogAmplitude.shape
      rw [Real.exp_neg]
      ring
    have hw := SinhNearLogPhaseIdentity.original hX.ne' hR.ne' s c m u p
    have hw' : cubic c p.1*Complex.exp ((I*((2*Real.pi:ℝ):ℂ))*
        ((TriplePhaseGeometry.phase (s*(X*Real.exp (p.1 3)*
          Real.sinh ((R/(X*Real.exp (p.1 3)))*p.2))) (frequency m p.1) u:ℝ):ℂ))=
        SinhNearLogPhase.wave 1 (R/X) (coefficients s R c m u) p := by
      simpa only [Complex.ofReal_mul,mul_assoc] using hw
    rw [kernel,SinhNearPhaseCoefficients.coefficients_eq hu,he,←hw']
    unfold AdmissibleShortSpatialAmplitude.amplitude AdmissibleShortSpatialAmplitude.coordinate
    ring

/-- The genuine spatial integral is exactly its smooth compact logarithmic kernel. -/
lemma integral_original {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (hR : 0<R)
    (s c : ℝ) (m : Fin 3→ℝ) (p : SinhNearLogPhase.Chart) :
    (∫u : Spatial,kernel χ T Δ Y₁ Y₂ s X R c m (p,u))=
      cubic c p.1*AdmissibleShortSinhPartition.original χ T Δ Y₁ Y₂ s (X*Real.exp (p.1 3))
        (frequency m p.1) ((R/(X*Real.exp (p.1 3)))*p.2) := by
  unfold AdmissibleShortSinhPartition.original TriplePhaseIntegral.integral
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  simpa only [div_one] using kernel_original χ hΔ hDT hY₁ hY₂ hX hR s c m p u
end DirichletWeylBound.AdmissibleShortSinhNearLogKernelIdentity
