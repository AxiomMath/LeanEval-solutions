module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalPowerSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma digamma_eq_regularized {z : ℂ} (hz : 0 < z.re) :
    digamma z = digamma 1 + 1 - z⁻¹ +
      ∑' m : ℕ, (((1 : ℂ)+(m+1 : ℕ))⁻¹ - (z+(m+1 : ℕ))⁻¹) := by
  have h := hasSum_digamma_difference (z := 1) (u := z-1) (by norm_num) (by simpa using hz)
  have hs : HasSum (fun m : ℕ => ((1 : ℂ)+m)⁻¹ - (z+m)⁻¹) (digamma z - digamma 1) := by
    have h' : HasSum (fun m : ℕ => (z-1)/(((1 : ℂ)+m)*(z+m))) (digamma z - digamma 1) := by
      simpa only [add_sub_cancel] using h
    apply HasSum.congr_fun h'
    intro m
    field_simp [add_nat_ne_zero hz m, add_nat_ne_zero (z := 1) (by norm_num) m]
    ring
  have he := hs.tsum_eq
  rw [hs.summable.tsum_eq_zero_add] at he
  simp only [Nat.cast_zero, add_zero, inv_one] at he
  linear_combination -he

lemma hasDerivAt_digamma_series {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt digamma (∑' m : ℕ, ((z+m)^2)⁻¹) z := by
  have hs : Summable (fun m : ℕ => 1/((m+1 : ℕ) : ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).comp_injective (add_left_injective 1)
  have hd : ∀ m w, 0 < w.re → HasDerivAt
      (fun w : ℂ => ((1 : ℂ)+(m+1 : ℕ))⁻¹ - (w+(m+1 : ℕ))⁻¹)
      (((w+(m+1 : ℕ))^2)⁻¹) w := by
    intro m w hw
    simpa using (hasDerivAt_inverse_nat_power 1 (m+1) hw).const_sub (((1 : ℂ)+(m+1 : ℕ))⁻¹)
  have htail := hasDerivAt_tsum_of_isPreconnected hs
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    hd (fun m w hw => norm_inverse_power_tail_le le_rfl hw m)
    (y₀ := (1 : ℂ)) (by norm_num) (by simp) hz
  have h0 : HasDerivAt (fun w : ℂ => digamma 1+1-w⁻¹) ((z^2)⁻¹) z := by
    simpa using (hasDerivAt_inverse_nat_power 1 0 hz).const_sub (digamma 1+1)
  have h := h0.add htail
  have he := (summable_inverse_power (k := 2) le_rfl hz).tsum_eq_zero_add
  simp only [Nat.cast_zero, add_zero] at he
  rw [← he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  exact digamma_eq_regularized hw

lemma iteratedDeriv_digamma_series (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv (n+1) digamma z =
      (-1 : ℂ)^n * ((n+1).factorial : ℂ) * (∑' m : ℕ, ((z+m)^(n+2))⁻¹) := by
  induction n generalizing z with
  | zero => simpa using (hasDerivAt_digamma_series hz).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (n+1) digamma =ᶠ[𝓝 z]
        (fun w : ℂ => (-1 : ℂ)^n * ((n+1).factorial : ℂ) * (∑' m : ℕ, ((w+m)^(n+2))⁻¹)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
      exact ih hw
    rw [heq.deriv_eq, ((hasDerivAt_inverse_power_sum (by omega : 2 ≤ n+2) hz).const_mul _).deriv]
    rw [pow_succ, show (n+1+1).factorial = (n+2)*(n+1).factorial from Nat.factorial_succ (n+1)]
    push_cast
    ring

lemma hasDerivAt_iteratedDeriv_digamma (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (iteratedDeriv n digamma)
      ((-1 : ℂ)^n * ((n+1).factorial : ℂ) * (∑' m : ℕ, ((z+m)^(n+2))⁻¹)) z := by
  cases n with
  | zero => simpa using hasDerivAt_digamma_series hz
  | succ n =>
    have h := (hasDerivAt_inverse_power_sum (by omega : 2 ≤ n+2) hz).const_mul
      ((-1 : ℂ)^n * ((n+1).factorial : ℂ))
    refine (h.congr_of_eventuallyEq (show iteratedDeriv (n+1) digamma =ᶠ[𝓝 z] _ from ?_)).congr_deriv ?_
    · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
      exact iteratedDeriv_digamma_series n hw
    · rw [pow_succ, show (n+1+1).factorial = (n+2)*(n+1).factorial from Nat.factorial_succ (n+1)]
      push_cast
      ring

end DirichletWeylBound.GammaEulerMellin
