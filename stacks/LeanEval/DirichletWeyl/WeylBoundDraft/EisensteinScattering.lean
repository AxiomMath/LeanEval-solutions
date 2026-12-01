module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinZeroArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TotientLSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinScattering

open Complex Classical EisensteinFourier EisensteinZeroArithmetic TotientLSeries

/-- The indicator of a trivial square of the inducing character. -/
def squareIndicator {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ^2 = 1 then 1 else 0

/-- The actual level-dependent arithmetic factor in the constant Fourier coefficient. -/
def scatteringSeries (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ((q.totient : ℂ)/(q : ℂ)^(2*s)) *
    riemannZeta (2*s-1)/(1 : DirichletCharacter ℂ q).LFunction (2*s)

/-- The scattering denominator is nonzero throughout the convergence region. -/
theorem scattering_denominator_ne_zero (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    (1 : DirichletCharacter ℂ q).LFunction (2*s) ≠ 0 := by
  have h : 1 < (2*s).re := by simp; linarith
  rw [DirichletCharacter.LFunction_eq_LSeries _ h]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re _ h

/-- The literal zero-mode modulus term uses the exact unit-group cardinality. -/
theorem zeroModulusTerm_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (r : ℕ+) : zeroModulusTerm χ s r =
      squareIndicator χ * (((q*r).totient : ℂ)/(q*r : ℂ)^(2*s)) := by
  rw [zeroModulusTerm, twistedKloosterman_zero_zero]
  unfold squareIndicator
  split_ifs <;> simp

/-- Evaluation of the genuine Kloosterman modulus series. -/
theorem tsum_zeroModulusTerm_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' r : ℕ+, zeroModulusTerm χ s r) = squareIndicator χ * scatteringSeries q s := by
  simp_rw [zeroModulusTerm_eq]
  rw [tsum_mul_left, totient_modulus_series q (by simp; linarith : 2 < (2*s).re)]
  rfl

/-- Fully normalized scattering coefficient for the actual Eisenstein series. -/
theorem constantCoefficient_scattering {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    constantCoefficient χ s y hy = (y : ℂ)^s +
      squareIndicator χ * ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s) *
      (y : ℂ)^(1-s) *
      (((q.totient : ℂ)/(q : ℂ)^(2*s)) *
        riemannZeta (2*s-1)/(1 : DirichletCharacter ℂ q).LFunction (2*s)) := by
  rw [constantCoefficient_formula χ hs y hy, tsum_zeroModulusTerm_eq χ hs]
  unfold scatteringSeries
  ring

/-- Nontrivial-square nebentypus annihilates the entire secondary constant term. -/
theorem constantCoefficient_nonquadratic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : constantCoefficient χ s y hy = (y : ℂ)^s := by
  rw [constantCoefficient_scattering χ hs y hy]
  simp [squareIndicator, hχ]

/-- The trivial-square case has precisely the totient/zeta/principal-L factor. -/
theorem constantCoefficient_quadratic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ^2 = 1) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : constantCoefficient χ s y hy = (y : ℂ)^s +
      ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s) * (y : ℂ)^(1-s) *
      (((q.totient : ℂ)/(q : ℂ)^(2*s)) *
        riemannZeta (2*s-1)/(1 : DirichletCharacter ℂ q).LFunction (2*s)) := by
  rw [constantCoefficient_scattering χ hs y hy]
  simp [squareIndicator, hχ]

end DirichletWeylBound.EisensteinScattering
