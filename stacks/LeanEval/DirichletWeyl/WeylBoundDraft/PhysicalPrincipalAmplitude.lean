module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TransverseAnisotropicAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPrincipalAmplitude
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- Exact phase adaptation of the genuine F. V=1 agrees with the full physical synthesis;
the scalar Mellin inversion normalization already belongs to F. -/
def amplitude (q : ℕ) (L : Fin 4 → ℝ) (r : ℝ) (F : Amplitude) : Amplitude :=
  TransverseAnisotropicAmplitude.amplitude q L 1 r F

lemma norm_amplitude (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (r : ℝ) (F : Amplitude) (s : Fin 4 → ℂ) (y : ℝ) :
    ‖amplitude q L r F s y‖=‖F s y‖ := by
  simpa only [amplitude,abs_one,one_mul] using
    TransverseAnisotropicAmplitude.norm_amplitude q L hL 1 r F s y

/-- The prescribed q-phase cancels exactly; original character and shifted dyadic factor remain. -/
lemma kernel_eq (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (r : ℝ) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (t : Space) (y : ℝ) :
    AnisotropicHMellin.kernel q L (amplitude q L r F) ρ t y=
      AnisotropicPhysicalKernel.kernel L F ρ r t y := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hp : (q:ℂ)^((y:ℂ)*I)*(q:ℂ)^(-(y:ℂ)*I)=1 := by
    rw [←Complex.cpow_add _ _ hq]
    simp
  unfold amplitude TransverseAnisotropicAmplitude.amplitude AnisotropicHMellin.kernel
    AnisotropicPhysicalKernel.kernel shift
  rw [SmoothUnitMellin.factor_shift]
  push_cast
  calc
    _ = (ShortMellinSeparation.character r y*F (verticalLine ρ t) y*
      (MellinScaling.factor L (verticalLine ρ t)*SmoothUnitMellin.scalePhase L y))*
      ((q:ℂ)^((y:ℂ)*I)*(q:ℂ)^(-(y:ℂ)*I)) := by ring
    _ = _ := by rw [hp,mul_one]

lemma continuous (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (r : ℝ) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) :
    Continuous (fun p : Space×ℝ=>amplitude q L r F (verticalLine ρ p.1) p.2) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hg : Continuous (fun p : Space×ℝ => (q:ℂ)^((p.2:ℂ)*I)*
      SmoothUnitMellin.scalePhase L p.2*ShortMellinSeparation.character r p.2) := by
    unfold SmoothUnitMellin.scalePhase MellinScaling.factor CubicPhaseMellin.shift ShortMellinSeparation.character
    fun_prop
  convert hg.mul hF using 1
  funext p
  simp only [amplitude,TransverseAnisotropicAmplitude.amplitude,ofReal_one,one_mul,Pi.mul_apply]

lemma differentiableAt_coordinate (q : ℕ) (L : Fin 4 → ℝ) (r : ℝ) (F : Amplitude)
    (s : Fin 4 → ℂ) (y : ℝ) (j : Fin 4)
    (hF : DifferentiableAt ℂ (fun z=>F (Function.update s j z) y) (s j)) :
    DifferentiableAt ℂ (fun z=>amplitude q L r F (Function.update s j z) y) (s j) := by
  exact hF.const_mul _

lemma differentiable_affine (q : ℕ) (L : Fin 4 → ℝ) (r : ℝ) (F : Amplitude)
    (s v : Fin 4 → ℂ) (y : ℝ)
    (hF : Differentiable ℂ (fun z=>F (fun i=>s i+z*v i) y)) :
    Differentiable ℂ (fun z=>amplitude q L r F (fun i=>s i+z*v i) y) := by
  exact hF.const_mul _

/-- Exact finite-y physical spectrum, with no additional V or 2pi normalization. -/
lemma spectrum_eq (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (r Y : ℝ) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (t : Space) :
    AnisotropicShear.spectrum (AnisotropicHMellin.kernel q L (amplitude q L r F) ρ) 1 Y t=
      MellinScaling.factor L (verticalLine ρ t)*∫y in Icc (-Y) Y,
        ShortMellinSeparation.character r y*F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y := by
  exact TransverseAnisotropicAmplitude.spectrum_eq q L (by norm_num) r Y F ρ t

end DirichletWeylBound.PhysicalPrincipalAmplitude
