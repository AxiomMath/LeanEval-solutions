module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothAFEPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaAFESeries

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SmoothZetaPolynomial

open Complex MeasureTheory
open SmoothAFEPolynomial

/-- The finite zeta Mellin polynomial uses the same fixed coefficients and logarithmic waves. -/
theorem polynomial_eq (δ t v : ℝ) (N : ℕ) :
    ZetaAFESeries.polynomial t N (AFEWeight.line δ v) =
      DirichletPolynomialConvolution.polynomial N (coefficient δ)
        (1 : DirichletCharacter ℂ 1) (t + v) := by
  unfold ZetaAFESeries.polynomial DirichletPolynomialConvolution.polynomial
  apply Finset.sum_congr rfl
  intro n hn
  rw [cpow_eq_coefficient_wave δ t v (Finset.mem_Icc.mp hn).1,
    ZetaAFESeries.principal_value, mul_one]

/-- The exact finite zeta representation retains the pole-cancelled common factor. -/
theorem smoothPolynomial_eq_integral (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (N : ℕ) :
    ZetaAFESeries.smoothPolynomial t N = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ v : ℝ, ZetaAFESeries.commonFactor t (AFEWeight.line δ v) *
        DirichletPolynomialConvolution.polynomial N (coefficient δ)
          (1 : DirichletCharacter ℂ 1) (t + v) := by
  simpa only [polynomial_eq] using ZetaAFESeries.smoothPolynomial_eq_line_integral t N hδ

theorem integrable_lineIntegrand (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (N : ℕ) :
    Integrable (fun v : ℝ => ZetaAFESeries.commonFactor t (AFEWeight.line δ v) *
      DirichletPolynomialConvolution.polynomial N (coefficient δ)
        (1 : DirichletCharacter ℂ 1) (t + v)) := by
  simp_rw [← polynomial_eq, ZetaAFESeries.polynomial, Finset.mul_sum]
  apply integrable_finsetSum
  intro n hn
  exact ZetaAFESeries.integrable_commonFactor_term t hδ (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)

/-- The degree-four pole killer costs only four powers of the shift height. -/
theorem exists_commonFactor_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t v : ℝ,
      ‖ZetaAFESeries.commonFactor t (AFEWeight.line δ v)‖ ≤
        C * (1 + |t|) ^ (δ / 2) * AFEWeight.envelope 4 v := by
  obtain ⟨C, hC, hb⟩ := SmoothAFEPolynomial.exists_commonFactor_bound δ hδ hδ'
  refine ⟨ZetaAFEWeight.lineConstant δ * C,
    mul_pos (ZetaAFEWeight.lineConstant_pos δ) hC, ?_⟩
  intro t v
  have h := hb 1 (1 : DirichletCharacter ℂ 1) t v
  rw [SmoothAFEPolynomial.commonFactor_eq_integrand] at h
  norm_num only [Nat.cast_one, Real.sqrt_one, div_one, Real.one_rpow, mul_one] at h
  rw [ZetaAFESeries.commonFactor, ZetaAFEWeight.integrand, norm_mul]
  calc
    _ ≤ (ZetaAFEWeight.lineConstant δ * (1 + |v|) ^ 4) *
        (C * (1 + |t|) ^ (δ / 2) * AFEWeight.envelope 0 v) :=
      mul_le_mul (ZetaAFEWeight.norm_poleKiller_line_le t δ v) h
        (norm_nonneg _) (by have := ZetaAFEWeight.lineConstant_pos δ; positivity)
    _ = _ := by unfold AFEWeight.envelope; ring

/-- Polynomial moments remain integrable against the zeta envelope. -/
theorem integrable_envelope_polynomial (δ t : ℝ) (N k : ℕ) :
    Integrable (fun v => AFEWeight.envelope 4 v *
      ‖DirichletPolynomialConvolution.polynomial N (coefficient δ)
        (1 : DirichletCharacter ℂ 1) (t + v)‖ ^ k) := by
  exact ShiftedPolynomialFourth.integrable_weighted_polynomial N (coefficient δ)
    (1 : DirichletCharacter ℂ 1) t (AFEWeight.envelope 4)
    (by unfold AFEWeight.envelope; fun_prop)
    (AFEWeight.integrable_envelope 4) (AFEWeight.envelope_nonneg 4) k

/-- Sharp small-line domination for the genuine pole-cancelled smooth zeta polynomial. -/
theorem exists_smoothPolynomial_domination (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (N : ℕ),
      ‖ZetaAFESeries.smoothPolynomial t N‖ ≤ C * (1 + |t|) ^ (δ / 2) *
        ∫ v : ℝ, AFEWeight.envelope 4 v *
          ‖DirichletPolynomialConvolution.polynomial N (coefficient δ)
            (1 : DirichletCharacter ℂ 1) (t + v)‖ := by
  obtain ⟨C, hC, hb⟩ := exists_commonFactor_bound δ hδ hδ'
  refine ⟨(2 * Real.pi)⁻¹ * C, by positivity, ?_⟩
  intro t N
  have hi : Integrable (fun v => AFEWeight.envelope 4 v *
      ‖DirichletPolynomialConvolution.polynomial N (coefficient δ)
        (1 : DirichletCharacter ℂ 1) (t + v)‖) := by
    simpa using integrable_envelope_polynomial δ t N 1
  have hint : ‖∫ v : ℝ, ZetaAFESeries.commonFactor t (AFEWeight.line δ v) *
      DirichletPolynomialConvolution.polynomial N (coefficient δ)
        (1 : DirichletCharacter ℂ 1) (t + v)‖ ≤ (C * (1 + |t|) ^ (δ / 2)) *
      ∫ v : ℝ, AFEWeight.envelope 4 v *
        ‖DirichletPolynomialConvolution.polynomial N (coefficient δ)
          (1 : DirichletCharacter ℂ 1) (t + v)‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    exact Filter.Eventually.of_forall fun v => by
      rw [norm_mul]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hb t v) (norm_nonneg _)
  rw [smoothPolynomial_eq_integral δ hδ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hint
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)

end DirichletWeylBound.SmoothZetaPolynomial
