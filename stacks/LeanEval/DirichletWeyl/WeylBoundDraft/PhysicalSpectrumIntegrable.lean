module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumRestriction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSpectrumIntegrable
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

lemma restricted (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude) (ρ : Fin 4 → ℝ)
    (r : ℝ) (S : Set ℝ) (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hi : Integrable (fun p : Space×ℝ=>‖F (verticalLine ρ p.1) p.2‖)) :
    Integrable (PhysicalSpectrumRestriction.spectrum L F ρ r S) :=
  (PhysicalSpectrumRestriction.integrable_mass L hL F ρ r S hF
    (hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).1

lemma full (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude) (ρ : Fin 4 → ℝ)
    (r : ℝ) (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hi : Integrable (fun p : Space×ℝ=>‖F (verticalLine ρ p.1) p.2‖)) :
    Integrable (AnisotropicPhysicalKernel.spectrum L F ρ r) := by
  have he : PhysicalSpectrumRestriction.spectrum L F ρ r univ=AnisotropicPhysicalKernel.spectrum L F ρ r := by
    funext t
    simp only [PhysicalSpectrumRestriction.spectrum,AnisotropicPhysicalKernel.spectrum,Measure.restrict_univ]
  rw [←he]
  exact restricted L hL F ρ r univ hF hi

end DirichletWeylBound.PhysicalSpectrumIntegrable
