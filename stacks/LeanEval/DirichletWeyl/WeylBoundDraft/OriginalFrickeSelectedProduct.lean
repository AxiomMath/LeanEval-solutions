module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinHeckeNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeSelectedProduct
open Complex MeasureTheory FrickeRamanujanSeries EisensteinCriticalDomain
open FrickeEisensteinCoefficient OriginalPoincareBessel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma critical_shift (t : ℝ) : criticalPoint t-1/2=I*(t:ℂ) := by
  unfold criticalPoint
  ring
lemma critical_double (t : ℝ) : 2*criticalPoint t=1+2*I*(t:ℂ) := by
  unfold criticalPoint
  ring

/-- Actual cusp-zero Fourier scalar in the existing K normalization. -/
def scalar (t : ℝ) (n : ℕ) : ℂ := prefactor χ (criticalPoint t)*
  divisorPolynomial ((χ⁻¹)^2) (n:ℤ) (1+2*I*(t:ℂ))*(n:ℂ)^(I*(t:ℂ))

lemma scalar_one (t : ℝ) : scalar χ t 1=prefactor χ (criticalPoint t) := by
  simp [scalar,divisorPolynomial_one]

lemma scalar_one_ne_zero (hχ : χ^2≠1) (t : ℝ) : scalar χ t 1≠0 := by
  rw [scalar_one]
  exact prefactor_critical_ne_zero χ t (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ)

/-- Exact original signed Fourier function at every positive index, no primitive-square hypothesis. -/
theorem fourier (hχ : χ^2≠1) (t : ℝ) (n : ℕ) (hn : 0<n)
    (y : ℝ) (hy : 0<y) :
    FrickeEisensteinContinuation.coefficient χ (n:ℤ) y hy (criticalPoint t)=
      scalar χ t n*profile (I*(t:ℂ)) (n:ℤ) y := by
  have hnZ : (n:ℤ)≠0 := Int.natCast_ne_zero.mpr hn.ne'
  rw [FrickeEisensteinContinuation.eq_critical χ hχ hnZ y hy t,extension,
    critical_shift,critical_double]
  simp only [Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg n)]
  unfold scalar profile
  simp only [Int.cast_natCast,Complex.ofReal_natCast,abs_of_nonneg (show (0:ℝ)≤n from Nat.cast_nonneg n)]
  ring

/-- The actual Fourier normalization gives the exact selected product Hecke coefficient. -/
theorem twisted_scalar (t : ℝ) (n : ℕ) :
    χ (n:ZMod q)*scalar χ t n=
      prefactor χ (criticalPoint t)*EisensteinHecke.coefficient q χ (-t) n := by
  rw [← FrickeEisensteinHeckeNormalization.polynomial_eq χ t n]
  unfold scalar
  ring

/-- Actual first-coefficient division, justified by nonvanishing rather than assumed. -/
theorem normalized_scalar (hχ : χ^2≠1) (t : ℝ) (n : ℕ) :
    χ (n:ZMod q)*scalar χ t n/scalar χ t 1=EisensteinHecke.coefficient q χ (-t) n := by
  rw [twisted_scalar,scalar_one]
  exact mul_div_cancel_left₀ _ (prefactor_critical_ne_zero χ t
    (FrickeEisensteinContinuation.inverse_nonquadratic χ hχ))

/-- Genuine right-half-plane L-series of the actual normalized cusp-zero Fourier scalars. -/
theorem LSeries_eq (hχ : χ^2≠1) (t : ℝ) {s : ℂ} (hs : 1<s.re) :
    LSeries (fun n => χ (n:ZMod q)*scalar χ t n/scalar χ t 1) s=
      EisensteinProductKernel.LProduct χ (-t) s := by
  simp_rw [normalized_scalar χ hχ]
  exact EisensteinHecke.LSeries_coefficient q χ (-t) hs

/-- At the center this selected continued product cubed is exactly the required sixth power. -/
theorem central_cube (t : ℝ) :
    EisensteinProductKernel.LProduct χ (-t) (1/2)^3=
      ((‖χ.LFunction (CompletedKernel.centralPoint (-t))‖^6:ℝ):ℂ) := by
  rw [EisensteinProductKernel.LProduct_central]
  norm_cast
  ring

end DirichletWeylBound.OriginalFrickeSelectedProduct
