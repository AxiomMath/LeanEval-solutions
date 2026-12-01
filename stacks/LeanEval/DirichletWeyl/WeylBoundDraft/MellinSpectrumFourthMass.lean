module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinSpectrumFourthMass
open Complex Real MeasureTheory ProductMellin

/-- Exact physical dilation and scalar amplitude on a normalized remainder spectrum. -/
def scaled (L : Fin 4 → ℝ) (A : ℂ) (σ : Fin 4 → ℝ) (R : Space 4 → ℂ) (t : Space 4) : ℂ :=
  MellinScaling.factor L (verticalLine σ t)*(A*R t)

lemma weighted_eq (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (A : ℂ) (σ : Fin 4 → ℝ)
    (R : Space 4 → ℂ) (t : Space 4) :
    (1+‖verticalLine σ t‖)^4*‖scaled L A σ R t‖=
      ((∏i,L i^σ i)*‖A‖)*((1+‖verticalLine σ t‖)^4*‖R t‖) := by
  rw [scaled,norm_mul,norm_mul,MellinScaling.norm_factor L hL]
  ring

lemma integrable (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (A : ℂ) (σ : Fin 4 → ℝ)
    (R : Space 4 → ℂ) (hi : Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R t‖)) :
    Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖scaled L A σ R t‖) := by
  simpa only [weighted_eq L hL A σ R] using hi.const_mul ((∏i,L i^σ i)*‖A‖)

/-- The full fourth-weighted mass scales without any imaginary-coordinate or packet-count loss. -/
lemma mass_eq (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (A : ℂ) (σ : Fin 4 → ℝ)
    (R : Space 4 → ℂ) :
    (∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖scaled L A σ R t‖)=
      ((∏i,L i^σ i)*‖A‖)*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) := by
  simp_rw [weighted_eq L hL A σ R]
  exact integral_const_mul _ _

end DirichletWeylBound.MellinSpectrumFourthMass
