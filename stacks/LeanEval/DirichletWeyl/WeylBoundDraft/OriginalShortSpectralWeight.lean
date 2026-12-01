module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAdmissibleShort
public import LeanEval.DirichletWeyl.WeylBoundDraft.OrdinaryMaassParameter
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalMaassParameter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalShortSpectralWeight
open Complex

/-- The actual ordinary/exceptional spectral point, with the threshold in the ordinary branch. -/
def point (lam : ℝ) : ℂ :=
  if 1/4≤lam then (OrdinaryMaassParameter.parameter lam:ℂ)
  else I*(ExceptionalMaassParameter.parameter lam:ℂ)

/-- The exact harmonic denominator on each of the two spectral branches. -/
def denominator (lam : ℝ) : ℝ :=
  if 1/4≤lam then Real.cosh (Real.pi*OrdinaryMaassParameter.parameter lam)
  else Real.cos (Real.pi*ExceptionalMaassParameter.parameter lam)

/-- The genuine NEW short-test multiplier multiplying the square of the first Fourier coefficient. -/
def weight (T Δ lam : ℝ) : ℝ := (AdmissibleShortTest.test T Δ (point lam)).re/denominator lam

lemma denominator_pos {lam : ℝ} (hlam : 0<lam) : 0<denominator lam := by
  by_cases h : 1/4≤lam
  · simpa only [denominator,ite_eq_left h] using Real.cosh_pos (Real.pi*OrdinaryMaassParameter.parameter lam)
  · simpa only [denominator,ite_eq_right h] using LowTestExceptionalPacket.cos_pos
      (ExceptionalMaassParameter.abs_parameter_lt_half hlam (le_of_not_ge h))

/-- Both original canonical transforms give exactly this multiplier; positivity of the original
cuspidal eigenvalue keeps the exceptional cosine away from zero. -/
theorem norm_sq (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {lam : ℝ} (hlam : 0<lam) :
    ‖OriginalPoincareBessel.transform (Complex.sqrt (1/4-(lam:ℂ))) 1
      (OriginalKLAdmissibleShort.seed T Δ)‖^2=weight T Δ lam := by
  apply (eq_div_iff (denominator_pos hlam).ne').mpr
  rw [mul_comm]
  by_cases h : 1/4≤lam
  · simpa only [point,denominator,ite_eq_left h,OrdinaryMaassParameter.canonical_order h] using
      OriginalKLAdmissibleShort.real_normalization hΔ hT (OrdinaryMaassParameter.parameter lam)
  · simpa only [point,denominator,ite_eq_right h,ExceptionalMaassParameter.canonical_order (le_of_not_ge h)] using
      OriginalKLAdmissibleShort.exceptional_normalization hΔ hT
        (ExceptionalMaassParameter.abs_parameter_lt_half hlam (le_of_not_ge h))

lemma nonneg (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {lam : ℝ} (hlam : 0<lam) : 0≤weight T Δ lam := by
  rw [←norm_sq T Δ hΔ hT hlam]
  exact sq_nonneg _

end DirichletWeylBound.OriginalShortSpectralWeight
