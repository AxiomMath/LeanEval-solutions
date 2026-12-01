module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaAFEWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFETail

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaAFESeries

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def term (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (n : ℂ) ^ (-CompletedKernel.centralPoint t) * ZetaAFEWeight.weight t (n : ℝ)

noncomputable def smoothPolynomial (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, term t n

noncomputable def weightedSeries (t : ℝ) : ℂ := ∑' n : ℕ, term t n

noncomputable def lineTerm (t : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  LSeries.term (fun k => (1 : DirichletCharacter ℂ 1) (k : ZMod 1))
      (CompletedKernel.centralPoint t + AFEWeight.line 2 v) n *
    ZetaAFEWeight.integrand t 1 (AFEWeight.line 2 v)

theorem term_zero (t : ℝ) : term t 0 = 0 := by simp [term]

theorem lineTerm_zero (t v : ℝ) : lineTerm t 0 v = 0 := by
  simp [lineTerm, LSeries.term_def]

theorem principal_value (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
  rw [show (n : ZMod 1) = 1 from Subsingleton.elim _ _]
  exact map_one _

/-- Each summand is the Mellin integrand of the corresponding pole-cancelled weight. -/
theorem lineTerm_eq {n : ℕ} (hn : n ≠ 0) (t v : ℝ) :
    lineTerm t n v = (n : ℂ) ^ (-CompletedKernel.centralPoint t) *
      ZetaAFEWeight.integrand t (n : ℝ) (AFEWeight.line 2 v) := by
  have heq : lineTerm t n v = ZetaAFEWeight.poleKiller t (AFEWeight.line 2 v) *
      AFESeries.lineTerm (1 : DirichletCharacter ℂ 1) t n v := by
    unfold lineTerm AFESeries.lineTerm ZetaAFEWeight.integrand
    norm_num
    ring
  rw [heq, AFESeries.lineTerm_eq hn, principal_value]
  simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul, ZetaAFEWeight.integrand]
  ring

theorem integrable_lineTerm (t : ℝ) (n : ℕ) : Integrable (lineTerm t n) := by
  by_cases hn : n = 0
  · subst n
    have h0 : lineTerm t 0 = 0 := funext (lineTerm_zero t)
    rw [h0]
    exact integrable_zero ℝ ℂ volume
  · change Integrable (fun v : ℝ => lineTerm t n v)
    simp_rw [lineTerm_eq hn]
    exact (ZetaAFEWeight.integrable_line t
      (by exact_mod_cast Nat.pos_of_ne_zero hn) (by norm_num : (0 : ℝ) < 2)).const_mul _

theorem term_eq_integral_lineTerm (t : ℝ) (n : ℕ) :
    term t n = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ v : ℝ, lineTerm t n v) := by
  by_cases hn : n = 0
  · subst n
    simp only [term_zero, lineTerm_zero, integral_zero, mul_zero]
  · simp_rw [lineTerm_eq hn]
    rw [integral_const_mul, term, ite_eq_right hn, ZetaAFEWeight.weight,
      VerticalContour.verticalIntegral]
    simp only [AFEWeight.line]
    ring

/-- The majorant is summable in the coefficient and integrable in the contour height. -/
theorem exists_lineTerm_majorant (t : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (v : ℝ),
      ‖lineTerm t n v‖ ≤ (A * (n : ℝ) ^ (-(5 / 2 : ℝ))) * AFEWeight.envelope 4 v := by
  obtain ⟨A, hA, hbound⟩ := ZetaAFEWeight.exists_strip_majorant t
    (x := 1) (by norm_num) (a := 2) (b := 2) (by norm_num) le_rfl
  refine ⟨A, hA, ?_⟩
  intro n v
  rw [lineTerm, norm_mul]
  have h := mul_le_mul (AFESeries.norm_LSeries_term_le (1 : DirichletCharacter ℂ 1) t v n)
    (hbound 2 ⟨le_rfl, le_rfl⟩ v) (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simpa only [mul_left_comm, mul_assoc] using h

theorem summable_integral_norm_lineTerm (t : ℝ) :
    Summable (fun n : ℕ => ∫ v : ℝ, ‖lineTerm t n v‖) := by
  obtain ⟨A, hA, hbound⟩ := exists_lineTerm_majorant t
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun v => norm_nonneg (lineTerm t n v)))
    (f := fun n : ℕ => (A * (n : ℝ) ^ (-(5 / 2 : ℝ))) * (∫ v : ℝ, AFEWeight.envelope 4 v))
  · intro n
    rw [← integral_const_mul]
    exact integral_mono (integrable_lineTerm t n).norm
      ((AFEWeight.integrable_envelope 4).const_mul _) (hbound n)
  · exact (hp.mul_left A).mul_right _

/-- Absolute convergence on the right gives the genuine zeta function. -/
theorem tsum_lineTerm (t v : ℝ) :
    (∑' n : ℕ, lineTerm t n v) = ZetaAFEWeight.integrand t 1 (AFEWeight.line 2 v) *
      riemannZeta (CompletedKernel.centralPoint t + AFEWeight.line 2 v) := by
  simp only [lineTerm]
  rw [tsum_mul_right]
  change LSeries (fun k => (1 : DirichletCharacter ℂ 1) (k : ZMod 1))
    (CompletedKernel.centralPoint t + AFEWeight.line 2 v) * _ = _
  rw [← (1 : DirichletCharacter ℂ 1).LFunction_eq_LSeries
    (by norm_num [CompletedKernel.centralPoint, AFEWeight.line]),
    DirichletCharacter.LFunction_modOne_eq]
  exact mul_comm _ _

/-- The integral-series interchange identifies the actual zeta contour piece. -/
theorem hasSum_term_rightPiece (t : ℝ) : HasSum (term t) (ZetaAFEKernel.rightPiece t 2) := by
  have h := hasSum_integral_of_summable_integral_norm (integrable_lineTerm t)
    (summable_integral_norm_lineTerm t)
  have h' := h.mul_left (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  have heq : (fun n : ℕ => (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ v : ℝ, lineTerm t n v)) =
      term t := funext fun n => (term_eq_integral_lineTerm t n).symm
  rw [heq] at h'
  simpa only [tsum_lineTerm, ZetaAFEWeight.rightPiece_eq_integral t 2 (by norm_num)] using h'

theorem summable_term (t : ℝ) : Summable (term t) := (hasSum_term_rightPiece t).summable

theorem rightPiece_eq_weightedSeries (t : ℝ) :
    ZetaAFEKernel.rightPiece t 2 = weightedSeries t :=
  (hasSum_term_rightPiece t).tsum_eq.symm

/-- The actual two-series zeta approximate functional equation, with both poles cancelled. -/
theorem zeta_eq_two_series (t : ℝ) :
    riemannZeta (CompletedKernel.centralPoint t) = weightedSeries t +
      ZetaAFEKernel.reflectionFactor t * weightedSeries (-t) := by
  rw [ZetaAFEKernel.zeta_eq_two_pieces t 2 (by norm_num),
    rightPiece_eq_weightedSeries, rightPiece_eq_weightedSeries]

theorem norm_zeta_le_two_series (t : ℝ) :
    ‖riemannZeta (CompletedKernel.centralPoint t)‖ ≤ ‖weightedSeries t‖ + ‖weightedSeries (-t)‖ := by
  simpa only [rightPiece_eq_weightedSeries] using
    ZetaAFEKernel.norm_zeta_le_two_pieces t 2 (by norm_num)

/-- All positive integer shifts give a uniform power majorant for the zeta summands. -/
theorem exists_term_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (n : ℕ),
      ‖term t n‖ ≤ C * (1 + |t|) ^ m * (n : ℝ) ^ (-(1 / 2 : ℝ) - 2 * m) := by
  obtain ⟨C, hC, hweight⟩ := ZetaAFEWeight.exists_weight_decay m hm
  refine ⟨C, hC, ?_⟩
  intro t n
  by_cases hn : n = 0
  · subst n
    rw [term_zero, norm_zero]
    positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hW := hweight t (n : ℝ) hnR
  have hc : ‖(n : ℂ) ^ (-CompletedKernel.centralPoint t)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp only [Complex.neg_re, CompletedKernel.central_re]
  calc
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖ZetaAFEWeight.weight t (n : ℝ)‖ := by
      rw [term, ite_eq_right hn, norm_mul, hc]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C * (1 + |t|) ^ m * (n : ℝ) ^ (-(2 * (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hnR.le _)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hnR]; ring

/-- Uniform truncation follows from the verified generic power-tail comparison. -/
theorem exists_weightedSeries_tail (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (N : ℕ), 1 ≤ N →
      ‖weightedSeries t - smoothPolynomial t N‖ ≤
        C * (1 + |t|) ^ m * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * m) := by
  obtain ⟨C, hC, hterm⟩ := exists_term_bound m hm
  refine ⟨C, hC, ?_⟩
  intro t N hN
  exact AFETail.norm_tsum_sub_sum_Icc_le (term t) (term_zero t) m hm
    (C * (1 + |t|) ^ m) (by positivity) (hterm t) N hN

/-- The common Mellin factor for finite zeta polynomials retains the pole cancellation. -/
noncomputable def commonFactor (t : ℝ) (z : ℂ) : ℂ := ZetaAFEWeight.integrand t 1 z

noncomputable def polynomial (t : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-CompletedKernel.centralPoint t - z)

theorem term_integrand_eq_common {n : ℕ} (hn : n ≠ 0) (t : ℝ) (z : ℂ) :
    (n : ℂ) ^ (-CompletedKernel.centralPoint t) * ZetaAFEWeight.integrand t (n : ℝ) z =
      commonFactor t z * (n : ℂ) ^ (-CompletedKernel.centralPoint t - z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [commonFactor, ZetaAFEWeight.integrand_eq, ZetaAFEWeight.integrand_eq]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, Complex.ofReal_natCast]
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hnC]
  ring

theorem integrable_commonFactor_term (t : ℝ) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun v : ℝ => commonFactor t (AFEWeight.line c v) *
      (n : ℂ) ^ (-CompletedKernel.centralPoint t - AFEWeight.line c v)) := by
  simp_rw [← term_integrand_eq_common hn]
  exact (ZetaAFEWeight.integrable_line t (by exact_mod_cast Nat.pos_of_ne_zero hn) hc).const_mul _

theorem term_eq_line_integral (t : ℝ) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : n ≠ 0) :
    term t n = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ v : ℝ, commonFactor t (AFEWeight.line c v) *
        (n : ℂ) ^ (-CompletedKernel.centralPoint t - AFEWeight.line c v)) := by
  simp_rw [← term_integrand_eq_common hn]
  rw [integral_const_mul, term, ite_eq_right hn,
    ZetaAFEWeight.weight_eq_line t (by exact_mod_cast Nat.pos_of_ne_zero hn) hc,
    VerticalContour.verticalIntegral]
  simp only [AFEWeight.line]
  ring

/-- Finite smooth zeta polynomials can be represented on any positive Mellin line. -/
theorem smoothPolynomial_eq_line_integral (t : ℝ) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    smoothPolynomial t N = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (∫ v : ℝ, commonFactor t (AFEWeight.line c v) * polynomial t N (AFEWeight.line c v)) := by
  simp only [polynomial, Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum, smoothPolynomial]
    apply Finset.sum_congr rfl
    intro n hn
    exact term_eq_line_integral t hc (by have := (Finset.mem_Icc.mp hn).1; omega)
  · intro n hn
    exact integrable_commonFactor_term t hc (by have := (Finset.mem_Icc.mp hn).1; omega)

end DirichletWeylBound.ZetaAFESeries
