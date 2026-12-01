module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTest
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SpectralTestMoments

open Complex MeasureTheory Set SpectralTest

/-- A fixed positive affine change of variable, in a form convenient for moment bounds. -/
theorem integral_affine (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ u, g u) = a * ∫ v, g (a * v + b) := by
  rw [Measure.integral_comp_mul_left (fun u => g (u+b)) a,
    integral_add_right_eq_self, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]
  field_simp

/-- Weighted affine dilation is controlled by a fixed second moment of its profile. -/
theorem affine_weighted_integral (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u)
    (hfi : Integrable (fun u => f u * (1 + |u|) ^ 2))
    {a : ℝ} (ha : 0 < a) (b p : ℝ) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun u => f ((u-b)/a) * (1 + |u|) ^ p) ∧
    (∫ u, f ((u-b)/a) * (1 + |u|) ^ p) ≤
      a * (1 + |b| + a) ^ p * ∫ v, f v * (1 + |v|) ^ 2 := by
  have hb0 : 0 < 1 + |b| + a := by positivity
  have hbound (v : ℝ) :
      f v * (1 + |a*v+b|) ^ p ≤
        (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ 2) := by
    have habs : 1 + |a*v+b| ≤ (1 + |b| + a) * (1 + |v|) := by
      have hh := abs_add_le (a*v) b
      rw [abs_mul, abs_of_pos ha] at hh
      nlinarith [abs_nonneg b, abs_nonneg v, mul_nonneg (abs_nonneg b) (abs_nonneg v)]
    calc
      _ ≤ f v * (((1 + |b| + a) * (1 + |v|)) ^ p) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) habs hp0) (hf0 v)
      _ = (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ p) := by
        rw [Real.mul_rpow hb0.le (by positivity)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.rpow_two] using
            (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + |v| from le_add_of_nonneg_right (abs_nonneg v)) hp2)) (hf0 v)
  have hi : Integrable (fun v => f v * (1 + |a*v+b|) ^ p) := by
    apply (hfi.const_mul ((1 + |b| + a) ^ p)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 v) (by positivity))]
      exact hbound v
  let g : ℝ → ℝ := fun u => f ((u-b)/a) * (1 + |u|) ^ p
  have he (v : ℝ) : g (a*v+b) = f v * (1 + |a*v+b|) ^ p := by
    dsimp [g]
    congr 2
    field_simp
    ring
  have hgi : Integrable g := by
    have hh : Integrable (fun v => g (a*v+b)) := hi.congr (Filter.Eventually.of_forall fun v => (he v).symm)
    have hshift := (integrable_comp_mul_left_iff (fun u => g (u+b)) ha.ne').mp hh
    simpa only [sub_eq_add_neg, neg_add_cancel_right] using hshift.comp_add_right (-b)
  refine ⟨hgi, ?_⟩
  change (∫ u, g u) ≤ _
  rw [integral_affine g ha b]
  simp_rw [he]
  calc
    _ ≤ a * ∫ v, (1 + |b| + a) ^ p * (f v * (1 + |v|) ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_mono hi (hfi.const_mul _) hbound) ha.le
    _ = _ := by rw [integral_const_mul]; ring

theorem integrable_exp_height_sq :
    Integrable (fun v : ℝ => Real.exp (-|v|) * (1 + |v|) ^ 2) := by
  have h0 := integrable_abs_pow_exp (a := 1) zero_lt_one 0
  have h1 := integrable_abs_pow_exp (a := 1) zero_lt_one 1
  have h2 := integrable_abs_pow_exp (a := 1) zero_lt_one 2
  refine ((h0.add (h1.const_mul 2)).add h2).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, pow_zero, pow_one, one_mul]
  ring_nf

theorem integrable_sech_height_sq :
    Integrable (fun v : ℝ => (1 / Real.cosh v) * (1 + |v|) ^ 2) := by
  have hc : Continuous (fun v : ℝ => 1 / Real.cosh v) :=
    continuous_const.div Real.continuous_cosh (fun v => (Real.cosh_pos v).ne')
  apply (integrable_exp_height_sq.const_mul 2).mono' (by fun_prop)
  filter_upwards [] with v
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * Real.exp (-|v|)) * (1 + |v|) ^ 2 :=
      mul_le_mul_of_nonneg_right (inv_cosh_le v) (by positivity)
    _ = _ := by ring

/-- Uniform fractional moments of the paired-sech test, including its exact dilation factor. -/
theorem exists_short_moment_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T Δ p : ℝ),
    0 < Δ → 0 ≤ p → p ≤ 2 →
    Integrable (fun u : ℝ => ‖shortTest T Δ (u : ℂ)‖ * (1 + |u|) ^ p) ∧
    (∫ u : ℝ, ‖shortTest T Δ (u : ℂ)‖ * (1 + |u|) ^ p) ≤
      C * Δ * (1 + |T| + Δ) ^ p := by
  let M : ℝ := ∫ v : ℝ, (1 / Real.cosh v) * (1 + |v|) ^ 2
  refine ⟨2 * (|M| + 1), by positivity, ?_⟩
  intro T Δ p hΔ hp0 hp2
  have hc : Continuous (fun v : ℝ => 1 / Real.cosh v) :=
    continuous_const.div Real.continuous_cosh (fun v => (Real.cosh_pos v).ne')
  obtain ⟨hip, hp⟩ := affine_weighted_integral (fun v => 1 / Real.cosh v) hc
    (fun v => by positivity) integrable_sech_height_sq hΔ T p hp0 hp2
  obtain ⟨hin, hn⟩ := affine_weighted_integral (fun v => 1 / Real.cosh v) hc
    (fun v => by positivity) integrable_sech_height_sq hΔ (-T) p hp0 hp2
  have he (u : ℝ) : ‖shortTest T Δ (u : ℂ)‖ * (1 + |u|) ^ p =
      (1 / Real.cosh ((u-T)/Δ)) * (1 + |u|) ^ p +
      (1 / Real.cosh ((u-(-T))/Δ)) * (1 + |u|) ^ p := by
    rw [norm_shortTest_real]
    simp only [sub_neg_eq_add]
    ring
  refine ⟨(hip.add hin).congr (Filter.Eventually.of_forall fun u => (he u).symm), ?_⟩
  simp_rw [he]
  rw [integral_add hip hin]
  have hm : M ≤ |M| + 1 := (le_abs_self M).trans (by linarith)
  have hh := add_le_add hp hn
  simp only [abs_neg] at hh
  apply hh.trans
  change Δ * (1 + |T| + Δ) ^ p * M + Δ * (1 + |T| + Δ) ^ p * M ≤ _
  calc
    _ = (2 * M) * Δ * (1 + |T| + Δ) ^ p := by ring
    _ ≤ _ := by gcongr

noncomputable def gaussianProfile (v : ℝ) : ℝ := Real.exp (-v ^ 2) * (v ^ 2 + 1 / 4)

theorem integrable_gaussianProfile_height_sq :
    Integrable (fun v => gaussianProfile v * (1 + |v|) ^ 2) := by
  have h0 := integrable_abs_pow_gaussian (a := 1) zero_lt_one 0
  have h1 := integrable_abs_pow_gaussian (a := 1) zero_lt_one 1
  have h2 := integrable_abs_pow_gaussian (a := 1) zero_lt_one 2
  have h3 := integrable_abs_pow_gaussian (a := 1) zero_lt_one 3
  have h4 := integrable_abs_pow_gaussian (a := 1) zero_lt_one 4
  refine (((((h0.const_mul (1/4)).add (h1.const_mul (1/2))).add
    (h2.const_mul (5/4))).add (h3.const_mul 2)).add h4).congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, gaussianProfile, pow_zero, pow_one, one_mul]
  rw [← sq_abs v]
  ring_nf

theorem lowTest_le_gaussianProfile {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ‖lowTest T (u : ℂ)‖ ≤ gaussianProfile (u/T) := by
  have hT0 : 0 < T := by linarith
  rw [norm_lowTest_real, gaussianProfile]
  have hsq : 1 ≤ T ^ 2 := by nlinarith
  have hh : (u ^ 2 + 1 / 4) / T ^ 2 ≤ (u/T) ^ 2 + 1 / 4 := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
    field_simp
    nlinarith
  calc
    _ = Real.exp (-(u / T) ^ 2) * ((u ^ 2 + 1 / 4) / T ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

/-- Uniform fractional moments of the low test. -/
theorem exists_low_moment_bound : ∃ C : ℝ, 0 < C ∧ ∀ (T p : ℝ),
    1 ≤ T → 0 ≤ p → p ≤ 2 →
    Integrable (fun u : ℝ => ‖lowTest T (u : ℂ)‖ * (1 + |u|) ^ p) ∧
    (∫ u : ℝ, ‖lowTest T (u : ℂ)‖ * (1 + |u|) ^ p) ≤ C * T ^ (1 + p) := by
  let M : ℝ := ∫ v, gaussianProfile v * (1 + |v|) ^ 2
  refine ⟨4 * (|M| + 1), by positivity, ?_⟩
  intro T p hT hp0 hp2
  have hT0 : 0 < T := by linarith
  have hc : Continuous gaussianProfile := by unfold gaussianProfile; fun_prop
  obtain ⟨hi, hh⟩ := affine_weighted_integral gaussianProfile hc (fun v => by
    unfold gaussianProfile; positivity) integrable_gaussianProfile_height_sq hT0 0 p hp0 hp2
  simp only [sub_zero, abs_zero, add_zero] at hi hh
  have hlo (u : ℝ) : ‖lowTest T (u : ℂ)‖ * (1 + |u|) ^ p ≤
      gaussianProfile (u/T) * (1 + |u|) ^ p :=
    mul_le_mul_of_nonneg_right (lowTest_le_gaussianProfile hT u) (by positivity)
  have hli : Integrable (fun u : ℝ => ‖lowTest T (u : ℂ)‖ * (1 + |u|) ^ p) := by
    have hcont : Continuous (fun u : ℝ => ‖lowTest T (u : ℂ)‖) :=
      ((differentiable_lowTest T).continuous.comp Complex.continuous_ofReal).norm
    apply hi.mono' (by fun_prop)
    filter_upwards [] with u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hlo u
  refine ⟨hli, (integral_mono hli hi hlo).trans (hh.trans ?_)⟩
  have hm0 : 0 ≤ M := integral_nonneg (fun v => by unfold gaussianProfile; positivity)
  have hm : M ≤ |M| + 1 := (le_abs_self M).trans (by linarith)
  have htwo : (2 : ℝ) ^ p ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp2
    norm_num at hh ⊢
    exact hh
  calc
    T * (1 + T) ^ p * M ≤ T * (2*T) ^ p * (|M| + 1) := by gcongr; linarith
    _ = (2 : ℝ) ^ p * (|M| + 1) * T ^ (1+p) := by
      rw [Real.mul_rpow (by norm_num) hT0.le, Real.rpow_add hT0, Real.rpow_one]
      ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.SpectralTestMoments

