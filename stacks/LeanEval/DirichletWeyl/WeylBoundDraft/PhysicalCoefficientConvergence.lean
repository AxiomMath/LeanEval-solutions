module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointFMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalTruncation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalCoefficientConvergence
open Complex Real Set MeasureTheory ProductMellin AnisotropicHMellin

/-- Genuine degree-nine radial/fourth-order scalar decay gives full physical coefficient mass. -/
lemma joint (F : Amplitude)(ρ : Fin 4→ℝ)(hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    {A W : ℝ}(hA : 0≤A)(hW : 0<W)
    (hb : ∀t : Space,∀y : ℝ,(1+‖t‖)^9*‖F (verticalLine ρ t) y‖≤A/(1+|y|/W)^4) :
    Integrable (fun p : Space×ℝ=>‖F (verticalLine ρ p.1) p.2‖) := by
  obtain ⟨C,hC,h⟩ := CarrierJointFMass.exists_bound ρ
  have hi := (h _ hF A W hA hW hb).1
  apply hi.mono' hF.norm.aestronglyMeasurable
  filter_upwards [] with p
  rw [norm_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

/-- The actual sheared scalar slice is absolutely integrable, including its unit character. -/
lemma slice (F : Amplitude)(ρ : Fin 4→ℝ)(hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    {A W : ℝ}(hA : 0≤A)(hW : 0<W)
    (hb : ∀t : Space,∀y : ℝ,(1+‖t‖)^9*‖F (verticalLine ρ t) y‖≤A/(1+|y|/W)^4)
    (r : ℝ)(t : Space) :
    Integrable (fun y : ℝ=>ShortMellinSeparation.character r y*
      F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y) := by
  have hc : Continuous (fun y : ℝ=>ShortMellinSeparation.character r y*
      F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y) := by
    simp_rw [PhaseSeparatedDual.shift_verticalLine]
    apply Continuous.mul
    · unfold ShortMellinSeparation.character
      fun_prop
    · exact hF.comp (show Continuous (fun y : ℝ=>(PhaseIntegralShear.translate t (-y),y)) by
        unfold PhaseIntegralShear.translate
        fun_prop)
  apply ((CarrierJointFMass.tail_integrable hW).1.const_mul A).mono' hc.aestronglyMeasurable
  filter_upwards [] with y
  rw [norm_mul,ShortMellinSeparation.norm_character,one_mul,PhaseSeparatedDual.shift_verticalLine]
  calc
    _ ≤ (1+‖PhaseIntegralShear.translate t (-y)‖)^9*
        ‖F (verticalLine ρ (PhaseIntegralShear.translate t (-y))) y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    _ ≤ A/(1+|y|/W)^4 := hb _ y
    _ = _ := by ring

end DirichletWeylBound.PhysicalCoefficientConvergence
