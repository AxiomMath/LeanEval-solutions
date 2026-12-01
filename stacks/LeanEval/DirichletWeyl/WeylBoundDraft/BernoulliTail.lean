module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BernoulliFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonstationaryTail
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BernoulliTail

open Complex MeasureTheory Set

noncomputable def integrand (t x : ℝ) : ℂ :=
  (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) * (x : ℂ) ^ NonstationaryTail.exponent t

noncomputable def fourierTerm (t : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  bernoulliTwoCoeff k * NonstationaryTail.integrand t (k : ℝ) x

theorem hasSum_fourierTerm (t x : ℝ) : HasSum (fun k => fourierTerm t k x) (integrand t x) := by
  have h := (hasSum_bernoulliTwo x).mul_right ((x : ℂ) ^ NonstationaryTail.exponent t)
  have e : (fun k : ℤ => fourierTerm t k x) = fun k : ℤ =>
      bernoulliTwoCoeff k * Complex.exp (2 * Real.pi * Complex.I * k * x) * (x : ℂ) ^ NonstationaryTail.exponent t := by
    funext k
    unfold fourierTerm NonstationaryTail.integrand NonstationaryTail.frequency
    push_cast
    ring_nf
  rw [e]
  exact h

theorem integrable_fourierTerm {t N : ℝ} (hN : 0 < N) (k : ℤ) :
    IntegrableOn (fourierTerm t k) (Ioi N) :=
  (NonstationaryTail.integrable_integrand hN).const_mul _

theorem integral_norm_fourierTerm {t N : ℝ} (hN : 0 < N) (k : ℤ) :
    (∫ x in Ioi N, ‖fourierTerm t k x‖) =
      ‖bernoulliTwoCoeff k‖ * ∫ x in Ioi N, x ^ (-(5 / 2 : ℝ)) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  exact (norm_mul _ _).trans (congrArg (‖bernoulliTwoCoeff k‖ * ·)
    (NonstationaryTail.norm_integrand (hN.trans hx)))

theorem summable_integral_norm_fourierTerm {t N : ℝ} (hN : 0 < N) :
    Summable (fun k : ℤ => ∫ x in Ioi N, ‖fourierTerm t k x‖) := by
  simp_rw [integral_norm_fourierTerm hN]
  exact summable_norm_bernoulliTwoCoeff.mul_right _

theorem integral_eq_tsum {t N : ℝ} (hN : 0 < N) :
    (∫ x in Ioi N, integrand t x) =
      ∑' k : ℤ, bernoulliTwoCoeff k * ∫ x in Ioi N, NonstationaryTail.integrand t (k : ℝ) x := by
  have h := integral_tsum_of_summable_integral_norm
    (integrable_fourierTerm (t := t) hN) (summable_integral_norm_fourierTerm (t := t) hN)
  simp_rw [(hasSum_fourierTerm t _).tsum_eq] at h
  rw [← h]
  congr 1
  ext k
  exact integral_const_mul _ _

theorem norm_integrand_le {t x : ℝ} (hx : 0 < x) :
    ‖integrand t x‖ ≤ (∑' k : ℤ, ‖bernoulliTwoCoeff k‖) * x ^ (-(5 / 2 : ℝ)) := by
  rw [← (hasSum_fourierTerm t x).tsum_eq]
  have he (k : ℤ) : ‖fourierTerm t k x‖ = ‖bernoulliTwoCoeff k‖ * x ^ (-(5 / 2 : ℝ)) := by
    exact (norm_mul _ _).trans (congrArg (‖bernoulliTwoCoeff k‖ * ·)
      (NonstationaryTail.norm_integrand hx))
  have hs : Summable (fun k => ‖fourierTerm t k x‖) := by
    simp_rw [he]
    exact summable_norm_bernoulliTwoCoeff.mul_right _
  apply (norm_tsum_le_tsum_norm hs).trans_eq
  simp_rw [he]
  exact tsum_mul_right

theorem integrable_integrand {t N : ℝ} (hN : 0 < N) :
    IntegrableOn (integrand t) (Ioi N) := by
  have hc : ContinuousOn (integrand t) (Ioi N) := by
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp ((periodizedBernoulli.continuous (by decide)).comp
        (AddCircle.continuous_mk' (1 : ℝ)))).continuousOn
    · intro x hx
      exact (hasDerivAt_ofReal_cpow_const (hN.trans hx).ne'
        (NonstationaryTail.exponent_ne_zero t)).continuousAt.continuousWithinAt
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 2 : ℝ) < -1) hN).const_mul
    (∑' k : ℤ, ‖bernoulliTwoCoeff k‖)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_integrand_le (hN.trans hx)

theorem norm_integral_le {t N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N) :
    ‖∫ x in Ioi N, integrand t x‖ ≤
      (4 * ∑' k : ℤ, ‖bernoulliTwoCoeff k‖ / |(k : ℝ)|) * N ^ (-(5 / 2 : ℝ)) := by
  have hNpos : 0 < N := by linarith
  let F (k : ℤ) : ℂ := bernoulliTwoCoeff k * ∫ x in Ioi N,
    NonstationaryTail.integrand t (k : ℝ) x
  let b (k : ℤ) : ℝ := (4 * N ^ (-(5 / 2 : ℝ))) * (‖bernoulliTwoCoeff k‖ / |(k : ℝ)|)
  have hb : Summable b := summable_norm_bernoulliTwoCoeff_div_abs.mul_left _
  have hle (k : ℤ) : ‖F k‖ ≤ b k := by
    by_cases hk : k = 0
    · subst k
      simp [F, b]
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    calc
      ‖F k‖ = ‖bernoulliTwoCoeff k‖ * ‖∫ x in Ioi N,
          NonstationaryTail.integrand t (k : ℝ) x‖ := norm_mul _ _
      _ ≤ ‖bernoulliTwoCoeff k‖ * (4 * N ^ (-(5 / 2 : ℝ)) / |(k : ℝ)|) :=
        mul_le_mul_of_nonneg_left (NonstationaryTail.norm_tail_le ht hN hk') (norm_nonneg _)
      _ = b k := by dsimp [b]; ring
  have hs : Summable (fun k => ‖F k‖) := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hb
  rw [integral_eq_tsum hNpos]
  calc
    ‖∑' k, F k‖ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, b k := hs.tsum_le_tsum hle hb
    _ = _ := by rw [tsum_mul_left]; ring

end DirichletWeylBound.BernoulliTail
