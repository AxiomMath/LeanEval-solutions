module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeight
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFESeries

open Complex MeasureTheory Filter Set
open scoped Topology

/-- One term of the genuine Gaussian-weighted Dirichlet series; its zero term vanishes. -/
noncomputable def term {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
      AFEWeight.weight χ t ((n : ℝ) / Real.sqrt (q : ℝ))

/-- The finite smooth Dirichlet polynomial. -/
noncomputable def smoothPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, term χ t n

/-- The full Gaussian-weighted series. -/
noncomputable def weightedSeries {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑' n : ℕ, term χ t n

/-- The auxiliary line-two summand separates the Dirichlet series from a common Mellin factor. -/
noncomputable def lineTerm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  LSeries.term (fun k => χ (k : ZMod q))
      (CompletedKernel.centralPoint t + AFEWeight.line 2 v) n *
    AFEWeight.integrand χ t (1 / Real.sqrt (q : ℝ)) (AFEWeight.line 2 v)

theorem term_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : term χ t 0 = 0 := by
  simp [term]

theorem lineTerm_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (t v : ℝ) : lineTerm χ t 0 v = 0 := by
  simp [lineTerm, LSeries.term_def]

variable {q : ℕ} [NeZero q]

theorem sqrt_modulus_pos : 0 < Real.sqrt (q : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos q)

omit [NeZero q] in
/-- Positive-real powers give the conductor square-root scaling without branch ambiguities. -/
theorem modulus_half_cpow (z : ℂ) :
    (q : ℂ) ^ (z / 2) = ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ z := by
  have h := Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg q) (1 / 2) z
  rw [← Real.sqrt_eq_rpow] at h
  have he : z / 2 = ((1 / 2 : ℝ) : ℂ) * z := by push_cast; ring
  simpa only [he, Complex.ofReal_natCast] using h

omit [NeZero q] in
theorem cpow_scale_sqrt_modulus (n : ℕ) (z : ℂ) :
    (n : ℂ) ^ (-z) * (q : ℂ) ^ (z / 2) =
      (((n : ℝ) / Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (-z) := by
  rw [ofReal_div, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _),
    Complex.cpow_neg ((Real.sqrt (q : ℝ) : ℝ) : ℂ), div_inv_eq_mul, modulus_half_cpow]
  rfl

omit [NeZero q] in
theorem inverse_sqrt_cpow (z : ℂ) :
    (((1 / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-z) = (q : ℂ) ^ (z / 2) := by
  simpa using (cpow_scale_sqrt_modulus (q := q) 1 z).symm

omit [NeZero q] in
/-- Each auxiliary summand is precisely the Mellin integrand of its weighted-series term. -/
theorem lineTerm_eq {n : ℕ} (hn : n ≠ 0) (χ : DirichletCharacter ℂ q) (t v : ℝ) :
    lineTerm χ t n v = χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
      AFEWeight.integrand χ t ((n : ℝ) / Real.sqrt (q : ℝ)) (AFEWeight.line 2 v) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (n : ℂ) ^ (-(CompletedKernel.centralPoint t + AFEWeight.line 2 v)) *
      (((1 / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-AFEWeight.line 2 v) =
      (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
        ((((n : ℝ) / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-AFEWeight.line 2 v) := by
    rw [neg_add, Complex.cpow_add _ _ hnC, inverse_sqrt_cpow, mul_assoc,
      cpow_scale_sqrt_modulus]
  rw [lineTerm, LSeries.term_def, ite_eq_right hn, div_eq_mul_inv, ← Complex.cpow_neg]
  unfold AFEWeight.integrand
  calc
    _ = χ (n : ZMod q) *
        ((n : ℂ) ^ (-(CompletedKernel.centralPoint t + AFEWeight.line 2 v)) *
          (((1 / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-AFEWeight.line 2 v)) *
        (χ.gammaFactor (AFEWeight.criticalPoint t + AFEWeight.line 2 v) /
          χ.gammaFactor (AFEWeight.criticalPoint t)) *
        Complex.exp (AFEWeight.line 2 v ^ 2) / AFEWeight.line 2 v := by ring
    _ = _ := by rw [hp]; ring

theorem integrable_lineTerm (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    Integrable (lineTerm χ t n) := by
  by_cases hn : n = 0
  · subst n
    convert (AFEWeight.integrable_line χ t
      (one_div_pos.mpr (sqrt_modulus_pos (q := q))) (by norm_num : (0 : ℝ) < 2)).const_mul (0 : ℂ) using 1
    ext v
    simp [lineTerm, LSeries.term_def]
  · change Integrable (fun v : ℝ => lineTerm χ t n v)
    simp_rw [lineTerm_eq hn]
    exact (AFEWeight.integrable_line χ t
      (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) sqrt_modulus_pos)
        (by norm_num : (0 : ℝ) < 2)).const_mul _

omit [NeZero q] in
theorem term_eq_integral_lineTerm (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    term χ t n = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ v : ℝ, lineTerm χ t n v) := by
  by_cases hn : n = 0
  · subst n
    simp only [term_zero, lineTerm_zero, integral_zero, mul_zero]
  · simp_rw [lineTerm_eq hn]
    rw [integral_const_mul, term, ite_eq_right hn, AFEWeight.weight, VerticalContour.verticalIntegral]
    simp only [AFEWeight.line]
    ring

omit [NeZero q] in
/-- The genuine L-series coefficients on this line are bounded by the summable exponent `-5/2`. -/
theorem norm_LSeries_term_le (χ : DirichletCharacter ℂ q) (t v : ℝ) (n : ℕ) :
    ‖LSeries.term (fun k => χ (k : ZMod q))
      (CompletedKernel.centralPoint t + AFEWeight.line 2 v) n‖ ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term_def]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_def, ite_eq_right hn, div_eq_mul_inv, ← Complex.cpow_neg, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hr : (-(CompletedKernel.centralPoint t + AFEWeight.line 2 v)).re = -(5 / 2 : ℝ) := by
      norm_num [CompletedKernel.centralPoint, AFEWeight.line]
    rw [hr]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hnR.le _) (χ.norm_le_one _)

/-- A single summable-in-`n`, integrable-in-`v` Gaussian majorant controls every summand. -/
theorem exists_lineTerm_majorant (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (v : ℝ),
      ‖lineTerm χ t n v‖ ≤ (A * (n : ℝ) ^ (-(5 / 2 : ℝ))) * Real.exp (-v ^ 2) := by
  obtain ⟨A, hA, hbound⟩ := AFEWeight.exists_strip_majorant χ t
    (x := 1 / Real.sqrt (q : ℝ)) (one_div_pos.mpr (sqrt_modulus_pos (q := q)))
      (a := 2) (b := 2) (by norm_num) le_rfl
  refine ⟨A, hA, ?_⟩
  intro n v
  rw [lineTerm, norm_mul]
  have h := mul_le_mul (norm_LSeries_term_le χ t v n) (hbound 2 ⟨le_rfl, le_rfl⟩ v)
    (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simpa only [mul_left_comm, mul_assoc] using h

/-- The common factor used for finite or infinite Mellin coefficient expansions. -/
noncomputable def commonFactor (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℂ :=
  (q : ℂ) ^ (z / 2) *
    (χ.gammaFactor (CompletedKernel.centralPoint t + z) / χ.gammaFactor (CompletedKernel.centralPoint t)) *
      Complex.exp (z ^ 2) / z

omit [NeZero q] in
/-- Arbitrary-line coefficient factorization for finite smooth-polynomial consumers. -/
theorem term_integrand_eq_common {n : ℕ} (hn : n ≠ 0) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (z : ℂ) :
    χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
      AFEWeight.integrand χ t ((n : ℝ) / Real.sqrt (q : ℝ)) z =
        commonFactor χ t z * χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t - z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (n : ℂ) ^ (-CompletedKernel.centralPoint t - z) * (q : ℂ) ^ (z / 2) =
      (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
        ((((n : ℝ) / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hnC, mul_assoc, cpow_scale_sqrt_modulus]
  unfold AFEWeight.integrand commonFactor
  change χ (n : ZMod q) * (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
      ((((n : ℝ) / Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ (-z) *
        (χ.gammaFactor (CompletedKernel.centralPoint t + z) / χ.gammaFactor (CompletedKernel.centralPoint t)) *
          Complex.exp (z ^ 2) / z) = _
  calc
    _ = χ (n : ZMod q) *
        ((n : ℂ) ^ (-CompletedKernel.centralPoint t) *
          ((((n : ℝ) / Real.sqrt (q : ℝ) : ℝ)) : ℂ) ^ (-z)) *
        (χ.gammaFactor (CompletedKernel.centralPoint t + z) / χ.gammaFactor (CompletedKernel.centralPoint t)) *
          Complex.exp (z ^ 2) / z := by ring
    _ = _ := by rw [← hp]; ring

/-- The integrals of the absolute values form a summable series. -/
theorem summable_integral_norm_lineTerm (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖lineTerm χ t n v‖) := by
  obtain ⟨A, hA, hbound⟩ := exists_lineTerm_majorant χ t
  have hg : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun v => norm_nonneg (lineTerm χ t n v)))
    (f := fun n : ℕ => (A * (n : ℝ) ^ (-(5 / 2 : ℝ))) * (∫ v : ℝ, Real.exp (-v ^ 2)))
  · intro n
    rw [← integral_const_mul]
    exact integral_mono (integrable_lineTerm χ t n).norm
      (hg.const_mul _) (hbound n)
  · exact (hp.mul_left A).mul_right _

/-- The line-two sum is the actual normalized completed kernel divided by its variable. -/
theorem tsum_lineTerm (χ : DirichletCharacter ℂ q) (t v : ℝ) :
    (∑' n : ℕ, lineTerm χ t n v) =
      CompletedKernel.kernel χ t (AFEWeight.line 2 v) / AFEWeight.line 2 v := by
  simp only [lineTerm]
  rw [tsum_mul_right]
  change LSeries (fun k => χ (k : ZMod q))
      (CompletedKernel.centralPoint t + AFEWeight.line 2 v) *
      AFEWeight.integrand χ t (1 / Real.sqrt (q : ℝ)) (AFEWeight.line 2 v) = _
  rw [← χ.LFunction_eq_LSeries (by norm_num [CompletedKernel.centralPoint, AFEWeight.line])]
  rw [CompletedKernel.kernel_right_expression χ t _
    (by norm_num [CompletedKernel.centralPoint, AFEWeight.line])]
  unfold AFEWeight.integrand
  rw [inverse_sqrt_cpow]
  unfold AFEWeight.criticalPoint CompletedKernel.centralPoint
  ring

/-- Absolute integral-series interchange proves convergence to the actual contour piece. -/
theorem hasSum_term_rightPiece (χ : DirichletCharacter ℂ q) (t : ℝ) :
    HasSum (term χ t) (AFEContour.rightPiece χ t 2) := by
  have h := hasSum_integral_of_summable_integral_norm (integrable_lineTerm χ t)
    (summable_integral_norm_lineTerm χ t)
  have h' := h.mul_left (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  have heq : (fun n : ℕ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ v : ℝ, lineTerm χ t n v)) =
      term χ t := funext fun n => (term_eq_integral_lineTerm χ t n).symm
  rw [heq] at h'
  suffices e : AFEContour.rightPiece χ t 2 =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ v : ℝ, ∑' n : ℕ, lineTerm χ t n v by
    rw [e]; exact h'
  simp_rw [tsum_lineTerm]
  rw [AFEContour.rightPiece, VerticalContour.verticalIntegral]
  simp only [AFEWeight.line, ofReal_inv, ofReal_mul, ofReal_ofNat]
  ring

theorem summable_term (χ : DirichletCharacter ℂ q) (t : ℝ) : Summable (term χ t) :=
  (hasSum_term_rightPiece χ t).summable

theorem rightPiece_eq_weightedSeries (χ : DirichletCharacter ℂ q) (t : ℝ) :
    AFEContour.rightPiece χ t 2 = weightedSeries χ t :=
  (hasSum_term_rightPiece χ t).tsum_eq.symm

/-- The genuine two-series GL1 approximate functional equation. -/
theorem LFunction_eq_two_series (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hχne : χ ≠ 1) (t : ℝ) :
    χ.LFunction (CompletedKernel.centralPoint t) = weightedSeries χ t +
      CompletedKernel.centralRootFactor χ t * weightedSeries χ⁻¹ (-t) := by
  rw [AFEContour.LFunction_eq_two_pieces χ hχ hχne t 2 (by norm_num),
    rightPiece_eq_weightedSeries, rightPiece_eq_weightedSeries]

theorem norm_LFunction_le_two_series (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hχne : χ ≠ 1) (t : ℝ) :
    ‖χ.LFunction (CompletedKernel.centralPoint t)‖ ≤
      ‖weightedSeries χ t‖ + ‖weightedSeries χ⁻¹ (-t)‖ := by
  simpa only [rightPiece_eq_weightedSeries] using
    AFEContour.norm_LFunction_le_two_pieces χ hχ hχne t 2 (by norm_num)

end DirichletWeylBound.AFESeries
