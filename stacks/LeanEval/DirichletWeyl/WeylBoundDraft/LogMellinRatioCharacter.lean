module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.LogMellinRatioCharacter
open ProductMellin CubicPhaseMellin ShortMellinSeparation

lemma ratio_character (z : Space 4) (y : ℝ) :
    character (ratio (expPoint z)) y=ratioPhase z (-y) := by
  unfold character ratioPhase
  rw [log_ratio_expPoint]
  congr 1
  push_cast
  ring

lemma exponential_shift (s : Fin 4 → ℂ) (z : Space 4) (y : ℝ) :
    Complex.exp (-∑i,shift s y i*(z i:ℂ))=
      Complex.exp (-∑i,s i*(z i:ℂ))*ratioPhase z y := by
  simpa only [logIntegrand,mul_one] using logIntegrand_shift (fun _ => 1) s z y

/-- The genuine positive Mellin synthesis character produces exactly the negative-y shear. -/
lemma weighted_character {x : ℝ} (hx : 0<x) (s : Fin 4 → ℂ) (z : Space 4) (y : ℝ) :
    Complex.exp (-∑i,s i*(z i:ℂ))*character (x*ratio (expPoint z)) y=
      character x y*Complex.exp (-∑i,shift s (-y) i*(z i:ℂ)) := by
  rw [character_mul hx (ratio_pos (expPoint_pos z)),ratio_character,exponential_shift]
  ring

end DirichletWeylBound.LogMellinRatioCharacter
