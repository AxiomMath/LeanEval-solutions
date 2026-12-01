module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTestExceptional
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrdinaryMaassParameter
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalMaassParameter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowSpectralWeight
open Complex

/-- The actual ordinary/exceptional spectral point, with the threshold in the ordinary branch. -/
def point (lam : ℝ) : ℂ :=
  if 1/4≤lam then (OrdinaryMaassParameter.parameter lam:ℂ)
  else I*(ExceptionalMaassParameter.parameter lam:ℂ)

/-- The exact harmonic denominator on each of the two spectral branches. -/
def denominator (lam : ℝ) : ℝ :=
  if 1/4≤lam then Real.cosh (Real.pi*OrdinaryMaassParameter.parameter lam)
  else Real.cos (Real.pi*ExceptionalMaassParameter.parameter lam)

/-- The genuine low-test multiplier multiplying the square of the first Fourier coefficient. -/
def weight (T lam : ℝ) : ℝ := (SpectralTest.lowTest T (point lam)).re/denominator lam

lemma denominator_pos {lam : ℝ} (hlam : 0<lam) : 0<denominator lam := by
  by_cases h : 1/4≤lam
  · simpa only [denominator,ite_eq_left h] using Real.cosh_pos (Real.pi*OrdinaryMaassParameter.parameter lam)
  · simpa only [denominator,ite_eq_right h] using LowTestExceptionalPacket.cos_pos
      (ExceptionalMaassParameter.abs_parameter_lt_half hlam (le_of_not_ge h))

/-- Both original canonical transforms give exactly this multiplier; positivity of the original
cuspidal eigenvalue keeps the exceptional cosine away from zero. -/
theorem norm_sq (T : ℝ) (hT : 0<T) {lam : ℝ} (hlam : 0<lam) :
    ‖OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1
      (OriginalKLLowTest.seed T)‖^2=weight T lam := by
  apply (eq_div_iff (denominator_pos hlam).ne').mpr
  rw [mul_comm]
  by_cases h : 1/4≤lam
  · simpa only [point,denominator,ite_eq_left h,OrdinaryMaassParameter.canonical_order h] using
      OriginalKLLowTest.normalization T hT (OrdinaryMaassParameter.parameter lam)
  · simpa only [point,denominator,ite_eq_right h,ExceptionalMaassParameter.canonical_order (le_of_not_ge h)] using
      OriginalKLLowTestExceptional.normalization T hT
        (ExceptionalMaassParameter.abs_parameter_lt_half hlam (le_of_not_ge h))

lemma nonneg (T : ℝ) (hT : 0<T) {lam : ℝ} (hlam : 0<lam) : 0≤weight T lam := by
  rw [←norm_sq T hT hlam]
  exact sq_nonneg _

end DirichletWeylBound.OriginalLowSpectralWeight
