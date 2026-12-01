module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffCuspScalarKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicFourierPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OffCuspMellinMultiplier
open Complex MeasureTheory
open scoped ComplexConjugate

/-- Actual additive offset in the reflected logarithmic matrix kernel. -/
def offset (c u : ℝ) : ℝ := 2*Real.log |c|+Real.log (1+u^2)

lemma reflected_eq (c r u : ℝ) : OffCuspScalarKernel.reflected c r u=-r-offset c u := by
  unfold OffCuspScalarKernel.reflected offset
  ring

/-- A vertical Mellin contour in the ordinary Fourier frequency convention. -/
def line (σ ξ : ℝ) : ℂ := (σ:ℂ)+I*((2*Real.pi*ξ:ℝ):ℂ)

lemma line_re (σ ξ : ℝ) : (line σ ξ).re=σ := by simp [line]

lemma phase_conj (L ξ : ℝ) :
    conj (LogarithmicTranslationFourier.phase L ξ)=Complex.exp (-I*((2*Real.pi*ξ:ℝ):ℂ)*(L:ℂ)) := by
  rw [LogarithmicTranslationFourier.phase,Real.fourierChar_apply,←Complex.exp_conj]
  congr 1
  simp only [map_mul,conj_ofReal,conj_I]
  push_cast
  ring

/-- The real Jacobian/tilt/phase multiplier is precisely the standard scattering power kernel. -/
theorem multiplier_eq {c : ℝ} (hc : c ≠ 0) (σ u ξ : ℝ) :
    ((|c|⁻¹:ℝ):ℂ)*(Real.exp (-Real.log (1+u^2)/2):ℂ)*
      (Real.exp (-(σ-1/2)*offset c u):ℂ)*conj (LogarithmicTranslationFourier.phase (offset c u) ξ) =
    ((|c|:ℝ):ℂ)^(-(2*line σ ξ))*EisensteinKernel.unitKernel (line σ ξ) u := by
  have hca : 0 < |c| := abs_pos.mpr hc
  have hu : 0 < 1+u^2 := by positivity
  have he : |c|⁻¹=Real.exp (-Real.log |c|) := by rw [Real.exp_neg,Real.exp_log hca]
  rw [he,phase_conj,EisensteinKernel.unitKernel,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hca.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ←Complex.ofReal_log hca.le,←Complex.ofReal_log hu.le]
  simp only [Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  unfold line offset
  push_cast
  ring

lemma norm_power (c σ ξ : ℝ) (hc : c ≠ 0) :
    ‖((|c|:ℝ):ℂ)^(-(2*line σ ξ))‖=|c|^(-(2*σ)) := by
  rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hc)]
  simp [line_re]

lemma norm_unitKernel (σ u ξ : ℝ) :
    ‖EisensteinKernel.unitKernel (line σ ξ) u‖=(1+u^2)^(-σ) := by
  rw [EisensteinKernel.norm_unitKernel,line_re]

/-- Uniform horizontal kernel majorant on the entire vertical contour. -/
lemma norm_beta_le (σ ξ : ℝ) :
    ‖∫ u : ℝ, EisensteinKernel.unitKernel (line σ ξ) u‖ ≤ ∫ u : ℝ, (1+u^2)^(-σ) := by
  simpa only [norm_unitKernel] using norm_integral_le_integral_norm
    (fun u : ℝ=>EisensteinKernel.unitKernel (line σ ξ) u)

end DirichletWeylBound.OffCuspMellinMultiplier
