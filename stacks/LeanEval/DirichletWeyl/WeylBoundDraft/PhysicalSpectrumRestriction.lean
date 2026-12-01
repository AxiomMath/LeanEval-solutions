module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRestrictedShear
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSpectrumRestriction
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin PhaseIntegralShear

/-- Literal restriction of the original physical spectrum to scalar frequencies in S. -/
def spectrum (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (S : Set ℝ) (t : Space) : ℂ :=
  MellinScaling.factor L (verticalLine ρ t)*∫y in S,
    ShortMellinSeparation.character r y*F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y

lemma spectrum_eq (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (S : Set ℝ) (t : Space) :
    AnisotropicRestrictedShear.spectrum (volume.restrict S) (AnisotropicPhysicalKernel.kernel L F ρ r) t=
      spectrum L F ρ r S t := by
  have hs (y : ℝ) : shift ρ (translate t (-y)) y=verticalLine ρ t := by
    rw [shift,PhaseSeparatedDual.shift_verticalLine,translate_translate]
    simp
  simp only [AnisotropicRestrictedShear.spectrum,spectrum]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [AnisotropicPhysicalKernel.kernel,hs,PhaseSeparatedDual.shift_verticalLine]
  ring

/-- Exact physical spectral mass is bounded by the genuine scalar-restricted F mass;
the shear changes neither its product measure nor its Mellin scale powers. -/
theorem integrable_mass (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (r : ℝ) (S : Set ℝ)
    (hF : Continuous (fun p : Space×ℝ => F (verticalLine ρ p.1) p.2))
    (hi : Integrable (fun p : Space×ℝ => ‖F (verticalLine ρ p.1) p.2‖) (volume.prod (volume.restrict S))) :
    Integrable (spectrum L F ρ r S) ∧
    (∫t : Space,‖spectrum L F ρ r S t‖)≤
      (∏i,L i^(ρ i))*(∫p : Space×ℝ,‖F (verticalLine ρ p.1) p.2‖ ∂volume.prod (volume.restrict S)) := by
  have hc := AnisotropicPhysicalKernel.continuous_kernel L F ρ r hF
  have hK : Integrable (fun p : Space×ℝ => AnisotropicPhysicalKernel.kernel L F ρ r p.1 p.2)
      (volume.prod (volume.restrict S)) :=
    (hi.mul_const (∏i,L i^(ρ i))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun p=>
      (AnisotropicPhysicalKernel.norm_kernel L hL F ρ r p.1 p.2).le))
  obtain ⟨his,hb⟩ := AnisotropicRestrictedShear.integrable_mass (volume.restrict S) _ hK
  have he : AnisotropicRestrictedShear.spectrum (volume.restrict S) (AnisotropicPhysicalKernel.kernel L F ρ r)=spectrum L F ρ r S :=
    funext (spectrum_eq L F ρ r S)
  rw [he] at his hb
  refine ⟨his,hb.trans_eq ?_⟩
  simp only [AnisotropicPhysicalKernel.norm_kernel L hL,integral_mul_const,mul_comm]

/-- Literal full spectrum equals its truncated integral plus its true complement. -/
lemma split (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (t : Space)
    (hi : Integrable (fun y : ℝ => ShortMellinSeparation.character r y*
      F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y)) :
    AnisotropicPhysicalKernel.spectrum L F ρ r t=spectrum L F ρ r S t+spectrum L F ρ r Sᶜ t := by
  unfold AnisotropicPhysicalKernel.spectrum spectrum
  rw [←integral_add_compl hS hi,mul_add]

/-- The finite physical spectrum matches the actual phase-adapted principal amplitude. -/
lemma finite_eq (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (r Y : ℝ) (t : Space) :
    spectrum L F ρ r (Icc (-Y) Y) t=
      AnisotropicShear.spectrum (kernel q L (PhysicalPrincipalAmplitude.amplitude q L r F) ρ) 1 Y t :=
  (PhysicalPrincipalAmplitude.spectrum_eq q L r Y F ρ t).symm

end DirichletWeylBound.PhysicalSpectrumRestriction
