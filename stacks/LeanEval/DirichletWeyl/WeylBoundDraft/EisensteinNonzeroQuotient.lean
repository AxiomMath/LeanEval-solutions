module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroLSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinNonzeroQuotient

open Complex EisensteinNonzeroLSeries EisensteinTwistedMoebius

/-- The arithmetic multiplier has the exact level normalization q^(-2s). -/
def arithmeticFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  (q : ℂ)^(-(2*s))*divisorPolynomial (χ^2) n (2*s)/(χ^2).LFunction (2*s)

/-- A fixed nonzero Fourier coefficient's explicit extension, with its actual Bessel factor. -/
def coefficientExtension {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ)
    (y : ℝ) (s : ℂ) : ℂ :=
  (2*(Real.pi : ℂ)^s / Gamma s) * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2) *
    (Real.sqrt y : ℂ) * BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y) * arithmeticFactor χ n s

/-- Sharpened absolute convergence for the very same frozen modulus term. -/
theorem summable_norm_frozen_modulusTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) {n : ℤ} (hn : n ≠ 0) :
    Summable (fun r : ℕ+ => ‖EisensteinNonzeroFourier.modulusTerm χ s n r‖) := by
  exact summable_norm_modulusTerm χ (z := 2*s) (by simp; linarith) hn

theorem frozen_modulus_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) {n : ℤ} (hn : n ≠ 0) :
    (∑' r : ℕ+, EisensteinNonzeroFourier.modulusTerm χ s n r) = arithmeticFactor χ n s := by
  exact modulus_series χ (z := 2*s) (by simp; linarith) hn

/-- Exact Gamma/Bessel/finite-divisor-over-L coefficient of the genuine Eisenstein series. -/
theorem fourierCoefficient_quotient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) {n : ℤ} (hn : n ≠ 0) (y : ℝ) (hy : 0 < y) :
    EisensteinNonzeroFourier.fourierCoefficient χ s n y hy = coefficientExtension χ n y s := by
  rw [EisensteinNonzeroFourier.fourierCoefficient_nonzero χ hs hn y hy,
    frozen_modulus_series χ (by linarith) hn]
  rfl

/-- A finite Dirichlet polynomial is entire, including negative output indices. -/
theorem differentiableAt_divisorPolynomial {q : ℕ} [NeZero q]
    (θ : DirichletCharacter ℂ q) (n : ℤ) (z : ℂ) :
    DifferentiableAt ℂ (divisorPolynomial θ n) z := by
  unfold divisorPolynomial
  apply DifferentiableAt.fun_sum
  intro ell hell
  have he : (ell : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hell).ne'
  exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (.inl he)).mul_const _

/-- The true denominator is nonzero throughout the larger half-plane. -/
theorem denominator_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : (χ^2).LFunction (2*s) ≠ 0 :=
  LFunction_ne_zero (χ^2) (by simp; linarith)

theorem differentiableAt_arithmeticFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (arithmeticFactor χ n) s := by
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hpow := htwo.neg.const_cpow (.inl hq)
  have hp := (differentiableAt_divisorPolynomial (χ^2) n (2*s)).comp s htwo
  have hne : 2*s ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hL := (DirichletCharacter.differentiableAt_LFunction (χ^2) (2*s) (.inl hne)).comp s htwo
  exact (hpow.mul hp).div hL (denominator_ne_zero χ hs)

/-- Genuine holomorphic continuation of each fixed nonzero coefficient only.
No summation over all signed indices is asserted here. -/
theorem analyticOnNhd_coefficientExtension {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    AnalyticOnNhd ℂ (coefficientExtension χ n y) {s : ℂ | 1/2 < s.re} := by
  have hdiff : ∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ (coefficientExtension χ n y) s := by
    intro s hs
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hnC : ((|(n : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hnR
    have harg : 0 < 2*Real.pi*|(n : ℝ)| * y := by positivity
    have hpiPow : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ)^u) s :=
      differentiableAt_id.const_cpow (.inl hpi)
    have hpre : DifferentiableAt ℂ (fun u : ℂ => 2*(Real.pi : ℂ)^u/Gamma u) s := by
      simpa only [div_eq_mul_inv] using! (hpiPow.const_mul 2).mul (differentiable_one_div_Gamma s)
    have hexp : DifferentiableAt ℂ (fun u : ℂ => u-1/2) s := differentiableAt_id.sub_const _
    have hnPow := hexp.const_cpow (.inl hnC)
    have hK := (BesselK.differentiable_K_order harg (s-1/2)).comp s hexp
    exact (((hpre.mul hnPow).mul_const (Real.sqrt y : ℂ)).mul hK).mul
      (differentiableAt_arithmeticFactor χ n hs)
  apply DifferentiableOn.analyticOnNhd
    (fun s hs => (hdiff s hs).differentiableWithinAt)
  exact isOpen_lt continuous_const Complex.continuous_re

end DirichletWeylBound.EisensteinNonzeroQuotient
