module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFESeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShiftedPolynomialFourth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SmoothAFEPolynomial

open Complex MeasureTheory
open DirichletPolynomialConvolution ExponentialMeanSquare

/-- The fixed coefficients of the polynomial on the positive Mellin line. -/
noncomputable def coefficient (δ : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ (-((1 / 2 + δ : ℝ) : ℂ))

theorem norm_coefficient {δ : ℝ} {n : ℕ} (hn : 0 < n) :
    ‖coefficient δ n‖ = (n : ℝ) ^ (-(1 / 2 + δ)) := by
  rw [coefficient, Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem norm_coefficient_le {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n) :
    ‖coefficient δ n‖ ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  rw [norm_coefficient hn]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- The complex power splits into fixed coefficients and the existing logarithmic wave. -/
theorem cpow_eq_coefficient_wave (δ t v : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-CompletedKernel.centralPoint t - AFEWeight.line δ v) =
      coefficient δ n * wave (-Real.log n) (t + v) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : -CompletedKernel.centralPoint t - AFEWeight.line δ v =
      -((1 / 2 + δ : ℝ) : ℂ) + -(I * ((t + v : ℝ) : ℂ)) := by
    unfold CompletedKernel.centralPoint AFEWeight.line
    push_cast
    ring
  rw [he, Complex.cpow_add _ _ hnC]
  congr 1
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (show (0 : ℝ) ≤ n by positivity)).symm]
  unfold wave
  congr 1
  push_cast
  ring

noncomputable def lineIntegrand {q : ℕ} (δ : ℝ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N : ℕ) (v : ℝ) : ℂ :=
  AFESeries.commonFactor χ t (AFEWeight.line δ v) * polynomial N (coefficient δ) χ (t + v)

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The common factor times a polynomial is the finite sum of actual weight integrands. -/
theorem lineIntegrand_eq_sum (δ : ℝ) (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) (v : ℝ) :
    lineIntegrand δ χ t N v =
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
        AFEWeight.integrand χ t ((n : ℝ) / Real.sqrt (q : ℝ)) (AFEWeight.line δ v) := by
  unfold lineIntegrand polynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [AFESeries.term_integrand_eq_common (Nat.ne_of_gt hn0), cpow_eq_coefficient_wave δ t v hn0]
  ring

theorem integrable_lineIntegrand (δ : ℝ) (hδ : 0 < δ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    Integrable (lineIntegrand δ χ t N) := by
  simp_rw [show lineIntegrand δ χ t N = fun v =>
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
        AFEWeight.integrand χ t ((n : ℝ) / Real.sqrt (q : ℝ)) (AFEWeight.line δ v) from
    funext (lineIntegrand_eq_sum δ χ t N)]
  apply integrable_finsetSum
  intro n hn
  exact (AFEWeight.integrable_line χ t
    (div_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1) AFESeries.sqrt_modulus_pos) hδ).const_mul _

/-- Exact finite Mellin representation on every positive line. -/
theorem smoothPolynomial_eq_integral (δ : ℝ) (hδ : 0 < δ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    AFESeries.smoothPolynomial χ t N =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, lineIntegrand δ χ t N v := by
  simp_rw [lineIntegrand_eq_sum]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [AFESeries.term, ite_eq_right hn0,
      AFEWeight.weight_eq_line χ t
        (div_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1) AFESeries.sqrt_modulus_pos) hδ,
      integral_const_mul]
    unfold VerticalContour.verticalIntegral AFEWeight.line
    ring
  · intro n hn
    exact (AFEWeight.integrable_line χ t
      (div_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1) AFESeries.sqrt_modulus_pos) hδ).const_mul _

omit [NeZero q] in
/-- The common factor is the original Mellin integrand at inverse square-root conductor. -/
theorem commonFactor_eq_integrand (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) :
    AFESeries.commonFactor χ t z =
      AFEWeight.integrand χ t (1 / Real.sqrt (q : ℝ)) z := by
  unfold AFESeries.commonFactor AFEWeight.integrand
  rw [AFESeries.inverse_sqrt_cpow]
  rfl

/-- Sharp conductor and height dependence of the finite-line common factor. -/
theorem exists_commonFactor_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t v : ℝ),
      ‖AFESeries.commonFactor χ t (AFEWeight.line δ v)‖ ≤
        C * (q : ℝ) ^ (δ / 2) * (1 + |t|) ^ (δ / 2) * AFEWeight.envelope 0 v := by
  obtain ⟨C, hC, hshift⟩ := GammaFactorShift.exists_gammaFactor_small_shift
  refine ⟨C * Real.exp (δ ^ 2) / δ, by positivity, ?_⟩
  intro q inst χ t v
  have hx : 0 < 1 / Real.sqrt (q : ℝ) := one_div_pos.mpr AFESeries.sqrt_modulus_pos
  have hxpow : (1 / Real.sqrt (q : ℝ)) ^ (-δ) = (q : ℝ) ^ (δ / 2) := by
    have h := congrArg norm (AFESeries.inverse_sqrt_cpow (q := q) (δ : ℂ))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_natCast_cpow_of_pos (NeZero.pos q)] at h
    simpa using h
  have harg : AFEWeight.criticalPoint t + AFEWeight.line δ v =
      1 / 2 + I * t + (δ : ℂ) + I * v := by
    unfold AFEWeight.criticalPoint AFEWeight.line
    ring
  have hb := AFEWeight.norm_integrand_le_of_gamma_bound χ t hx hδ
    (B := C * (1 + |t|) ^ (δ / 2) * Real.exp (6 * |v|)) (by positivity) v
    (by rw [harg]; exact hshift q χ δ t v hδ.le hδ')
  rw [commonFactor_eq_integrand]
  calc
    _ ≤ (1 / Real.sqrt (q : ℝ)) ^ (-δ) *
      (C * (1 + |t|) ^ (δ / 2) * Real.exp (6 * |v|)) *
        Real.exp (δ ^ 2) * Real.exp (-v ^ 2) / δ := hb
    _ = _ := by
      rw [hxpow]
      unfold AFEWeight.envelope
      rw [sub_eq_add_neg, Real.exp_add]
      ring

omit [NeZero q] in
/-- Every weighted polynomial power is integrable against the Gaussian envelope. -/
theorem integrable_envelope_polynomial (δ : ℝ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (N k : ℕ) :
    Integrable (fun v => AFEWeight.envelope 0 v * ‖polynomial N (coefficient δ) χ (t + v)‖ ^ k) := by
  exact ShiftedPolynomialFourth.integrable_weighted_polynomial N (coefficient δ) χ t
    (AFEWeight.envelope 0) (by unfold AFEWeight.envelope; fun_prop)
    (AFEWeight.integrable_envelope 0) (AFEWeight.envelope_nonneg 0) k

/-- The finite smooth AFE polynomial is bounded by a Gaussian average of shifted polynomials. -/
theorem exists_smoothPolynomial_domination (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ),
      ‖AFESeries.smoothPolynomial χ t N‖ ≤
        C * (q : ℝ) ^ (δ / 2) * (1 + |t|) ^ (δ / 2) *
          ∫ v : ℝ, AFEWeight.envelope 0 v * ‖polynomial N (coefficient δ) χ (t + v)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_commonFactor_bound δ hδ hδ'
  refine ⟨(2 * Real.pi)⁻¹ * C, by positivity, ?_⟩
  intro q inst χ t N
  have hi : Integrable (fun v => AFEWeight.envelope 0 v *
      ‖polynomial N (coefficient δ) χ (t + v)‖) := by
    simpa using integrable_envelope_polynomial δ χ t N 1
  have hb : ‖∫ v : ℝ, lineIntegrand δ χ t N v‖ ≤
      (C * (q : ℝ) ^ (δ / 2) * (1 + |t|) ^ (δ / 2)) *
        ∫ v : ℝ, AFEWeight.envelope 0 v * ‖polynomial N (coefficient δ) χ (t + v)‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul _)
    exact Filter.Eventually.of_forall fun v => by
      rw [lineIntegrand, norm_mul]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hbound q χ t v)
        (norm_nonneg (polynomial N (coefficient δ) χ (t + v)))
  rw [smoothPolynomial_eq_integral δ hδ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)

end DirichletWeylBound.SmoothAFEPolynomial
