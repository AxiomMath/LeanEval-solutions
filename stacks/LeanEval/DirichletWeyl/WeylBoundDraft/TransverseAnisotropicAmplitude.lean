module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothUnitMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.TransverseAnisotropicAmplitude
open ProductMellin

/-- Exact q/dyadic normalization of a true transverse scalar-y transform. -/
def amplitude (q : ℕ) (L : Fin 4 → ℝ) (V x : ℝ) (F : (Fin 4 → ℂ) → ℝ → ℂ)
    (s : Fin 4 → ℂ) (y : ℝ) : ℂ :=
  (V:ℂ)*(q:ℂ)^((y:ℂ)*I)*SmoothUnitMellin.scalePhase L y*ShortMellinSeparation.character x y*F s y

lemma scalePhase_neg_mul (L : Fin 4 → ℝ) (y : ℝ) :
    SmoothUnitMellin.scalePhase L (-y)*SmoothUnitMellin.scalePhase L y=1 := by
  unfold SmoothUnitMellin.scalePhase MellinScaling.factor
  rw [←Complex.exp_add]
  have he : (∑i,(CubicPhaseMellin.shift (fun _ => 0) (-y) i)*(Real.log (L i):ℂ))+
      (∑i,(CubicPhaseMellin.shift (fun _ => 0) y i)*(Real.log (L i):ℂ))=0 := by
    simp [CubicPhaseMellin.shift,Fin.sum_univ_succ]
    ring
  rw [he,Complex.exp_zero]

lemma norm_amplitude (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (V x : ℝ) (F : (Fin 4 → ℂ) → ℝ → ℂ) (s : Fin 4 → ℂ) (y : ℝ) :
    ‖amplitude q L V x F s y‖=|V| * ‖F s y‖ := by
  have hq : ‖(q:ℂ)^((y:ℂ)*I)‖=1 := by simpa using AnisotropicHMellin.norm_qphase q (-y)
  simp only [amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,hq,
    SmoothUnitMellin.norm_scalePhase L hL,ShortMellinSeparation.norm_character,mul_one]

/-- Exact cancellation at the sheared argument, including the prescribed q^-iy. -/
lemma kernel_shift (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (V x : ℝ)
    (F : (Fin 4 → ℂ) → ℝ → ℂ) (ρ : Fin 4 → ℝ) (t : Space 4) (y : ℝ) :
    AnisotropicHMellin.kernel q L (amplitude q L V x F) ρ (PhaseIntegralShear.translate t (-y)) y=
      (V:ℂ)*MellinScaling.factor L (verticalLine ρ t)*ShortMellinSeparation.character x y*
        F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hp : (q:ℂ)^((y:ℂ)*I)*(q:ℂ)^(-(y:ℂ)*I)=1 := by rw [←Complex.cpow_add _ _ hq];simp
  unfold AnisotropicHMellin.kernel amplitude
  rw [←PhaseSeparatedDual.shift_verticalLine,SmoothUnitMellin.factor_shift]
  have hL := scalePhase_neg_mul L y
  calc
    _ = ((V:ℂ)*MellinScaling.factor L (verticalLine ρ t)*ShortMellinSeparation.character x y*
      F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y)*
      ((q:ℂ)^((y:ℂ)*I)*(q:ℂ)^(-(y:ℂ)*I))*
      (SmoothUnitMellin.scalePhase L (-y)*SmoothUnitMellin.scalePhase L y) := by ring
    _ = _ := by rw [hp,hL];ring

/-- Literal finite-y anisotropic spectrum of the actual normalized amplitude. -/
theorem spectrum_eq (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) {V : ℝ} (hV : V≠0) (x U : ℝ)
    (F : (Fin 4 → ℂ) → ℝ → ℂ) (ρ : Fin 4 → ℝ) (t : Space 4) :
    AnisotropicShear.spectrum (AnisotropicHMellin.kernel q L (amplitude q L V x F) ρ) V U t=
      MellinScaling.factor L (verticalLine ρ t)*∫y in Icc (-U) U,ShortMellinSeparation.character x y*
        F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y := by
  unfold AnisotropicShear.spectrum
  simp_rw [kernel_shift,mul_assoc]
  rw [integral_const_mul,integral_const_mul]
  have hVc : (V:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hV
  field_simp

end DirichletWeylBound.TransverseAnisotropicAmplitude
