module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex MeasureTheory

/-- Fourier coefficients of the continuous periodic second Bernoulli polynomial. -/
noncomputable def bernoulliTwoCoeff (k : ℤ) : ℂ :=
  -(2 : ℂ) / (2 * Real.pi * I * k) ^ 2

@[simp] theorem bernoulliTwoCoeff_zero : bernoulliTwoCoeff 0 = 0 := by
  simp [bernoulliTwoCoeff]

theorem summable_bernoulliTwoCoeff : Summable bernoulliTwoCoeff := by
  change Summable (fun k : ℤ => -(2 : ℂ) / (2 * Real.pi * I * k) ^ 2)
  simpa [bernoulliTwoCoeff] using (summable_bernoulli_fourier (k := 2) (by decide))

theorem summable_norm_bernoulliTwoCoeff : Summable (fun k => ‖bernoulliTwoCoeff k‖) :=
  summable_bernoulliTwoCoeff.norm

/-- The Fourier series, with absolute convergence inherited from the coefficient series. -/
theorem hasSum_bernoulliTwo (x : ℝ) :
    HasSum (fun k : ℤ => bernoulliTwoCoeff k *
      Complex.exp (2 * Real.pi * I * k * x))
      (periodizedBernoulli 2 (x : UnitAddCircle) : ℂ) := by
  let B : C(UnitAddCircle, ℂ) :=
    ⟨fun x => (periodizedBernoulli 2 x : ℂ),
      continuous_ofReal.comp (periodizedBernoulli.continuous (by decide))⟩
  have hc (k : ℤ) : fourierCoeff B k = bernoulliTwoCoeff k := by
    change fourierCoeff (Complex.ofReal ∘ periodizedBernoulli 2) k = bernoulliTwoCoeff k
    simpa [B,bernoulliTwoCoeff] using (fourierCoeff_bernoulli_eq (k := 2) (by decide) k)
  have hs : Summable (fourierCoeff B) := summable_bernoulliTwoCoeff.congr (fun k => (hc k).symm)
  have h := has_pointwise_sum_fourier_series_of_summable hs (x : UnitAddCircle)
  change HasSum _ (B (x : UnitAddCircle))
  simpa only [hc, smul_eq_mul, fourier_coe_apply, ofReal_one, div_one, ContinuousMap.coe_mk]
    using h

theorem periodizedBernoulli_two_eq_fract (x : ℝ) :
    periodizedBernoulli 2 (x : UnitAddCircle) =
      (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  rw [← AddCircle.coe_fract x]
  unfold periodizedBernoulli
  rw [AddCircle.liftIco_coe_apply]
  · simp [bernoulliFun_two]
  · simpa using (show Int.fract x ∈ Set.Ico (0 : ℝ) 1 from
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)

theorem norm_bernoulliTwoCoeff (k : ℤ) :
    ‖bernoulliTwoCoeff k‖ = 1 / (2 * Real.pi ^ 2 * |(k : ℝ)| ^ 2) := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold bernoulliTwoCoeff
  rw [norm_div, norm_neg, norm_pow]
  simp only [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    norm_I, mul_one, norm_intCast]
  field_simp

/-- The extra inverse frequency needed for the nonstationary tail remains summable. -/
theorem summable_norm_bernoulliTwoCoeff_div_abs :
    Summable (fun k : ℤ => ‖bernoulliTwoCoeff k‖ / |(k : ℝ)|) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ summable_norm_bernoulliTwoCoeff
  intro k
  by_cases hk : k = 0
  · subst k
    simp
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
  exact div_le_self (norm_nonneg _) hkabs

end DirichletWeylBound
