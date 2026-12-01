module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.NonstationaryTail

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def exponent (t : ℝ) : ℂ := -(5 / 2 : ℂ) - I * t
noncomputable def frequency (k : ℝ) : ℂ := ((2 * Real.pi * k : ℝ) : ℂ) * I
noncomputable def integrand (t k x : ℝ) : ℂ :=
  Complex.exp (frequency k * x) * (x : ℂ) ^ exponent t
noncomputable def denominator (t k x : ℝ) : ℂ := frequency k + exponent t / x
noncomputable def primitive (t k x : ℝ) : ℂ := integrand t k x / denominator t k x
noncomputable def correction (t k x : ℝ) : ℂ :=
  integrand t k x * exponent t / ((x : ℂ) ^ 2 * denominator t k x ^ 2)

theorem exponent_re (t : ℝ) : (exponent t).re = -(5 / 2 : ℝ) := by
  norm_num [exponent]

theorem exponent_ne_zero (t : ℝ) : exponent t ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [exponent_re] at hh
  norm_num at hh

theorem norm_exponent_le {t : ℝ} (ht : 2 ≤ t) : ‖exponent t‖ ≤ 3 * t := by
  have hh := norm_sub_le (-(5 / 2 : ℂ)) (I * (t : ℂ))
  norm_num [norm_mul, abs_of_nonneg (by linarith : 0 ≤ t)] at hh
  change ‖-(5 / 2 : ℂ) - I * t‖ ≤ 3 * t
  linarith

theorem norm_frequency (k : ℝ) : ‖frequency k‖ = 2 * Real.pi * |k| := by
  simp only [frequency, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
  rw [abs_of_pos Real.pi_pos]
  norm_num

theorem norm_integrand {t k x : ℝ} (hx : 0 < x) :
    ‖integrand t k x‖ = x ^ (-(5 / 2 : ℝ)) := by
  rw [integrand, norm_mul, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, exponent_re]
  have hzero : (frequency k * (x : ℂ)).re = 0 := by simp [frequency]
  rw [hzero, Real.exp_zero, one_mul]

theorem norm_denominator_lower {t k x : ℝ} (ht : 2 ≤ t) (hx : t ≤ x)
    (hk : 1 ≤ |k|) : |k| ≤ ‖denominator t k x‖ := by
  have hxpos : 0 < x := by linarith
  have hw : ‖exponent t / (x : ℂ)‖ ≤ 3 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
    apply (div_le_iff₀ hxpos).mpr
    exact (norm_exponent_le ht).trans (by linarith)
  have hh : ‖frequency k‖ ≤ ‖denominator t k x‖ + ‖exponent t / (x : ℂ)‖ := by
    have he : frequency k = denominator t k x - exponent t / x := by
      unfold denominator
      ring
    rw [he]
    exact norm_sub_le _ _
  rw [norm_frequency] at hh
  have hp : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpk := mul_le_mul_of_nonneg_right hp (abs_nonneg k)
  nlinarith

theorem denominator_ne_zero {t k x : ℝ} (ht : 2 ≤ t) (hx : t ≤ x)
    (hk : 1 ≤ |k|) : denominator t k x ≠ 0 := by
  have hh := norm_denominator_lower ht hx hk
  intro he
  rw [he, norm_zero] at hh
  linarith

theorem hasDerivAt_integrand {t k x : ℝ} (hx : 0 < x) :
    HasDerivAt (integrand t k) (integrand t k x * denominator t k x) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have he := (hc.const_mul (frequency k)).cexp
  have hp := hasDerivAt_ofReal_cpow_const hx.ne' (exponent_ne_zero t)
  have h := he.mul hp
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine h.congr_deriv ?_
  simp only [integrand, denominator, Complex.cpow_sub _ _ hxne, Complex.cpow_one]
  field_simp

theorem hasDerivAt_denominator {t k x : ℝ} (hx : 0 < x) :
    HasDerivAt (denominator t k) (-exponent t / (x : ℂ) ^ 2) x := by
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hh := ((hasDerivAt_const x (exponent t)).div hc hxne).const_add (frequency k)
  refine hh.congr_deriv ?_
  ring

theorem hasDerivAt_primitive {t k x : ℝ} (hx : 0 < x)
    (hD : denominator t k x ≠ 0) :
    HasDerivAt (primitive t k) (integrand t k x + correction t k x) x := by
  have hh := (hasDerivAt_integrand (t := t) (k := k) hx).div
    (hasDerivAt_denominator hx) hD
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine hh.congr_deriv ?_
  unfold correction
  field_simp
  ring

theorem norm_primitive_le {t k x : ℝ} (ht : 2 ≤ t) (hx : t ≤ x)
    (hk : 1 ≤ |k|) : ‖primitive t k x‖ ≤ x ^ (-(5 / 2 : ℝ)) / |k| := by
  have hxpos : 0 < x := by linarith
  rw [primitive, norm_div, norm_integrand hxpos]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (norm_denominator_lower ht hx hk)

theorem norm_correction_le {t k x : ℝ} (ht : 2 ≤ t) (hx : t ≤ x)
    (hk : 1 ≤ |k|) :
    ‖correction t k x‖ ≤ (‖exponent t‖ / |k| ^ 2) * x ^ (-(9 / 2 : ℝ)) := by
  have hxpos : 0 < x := by linarith
  have hd := norm_denominator_lower ht hx hk
  rw [correction, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos, norm_integrand hxpos]
  calc
    _ ≤ (x ^ (-(5 / 2 : ℝ)) * ‖exponent t‖) / (x ^ 2 * |k| ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg k) hd 2) (sq_nonneg x)
    _ = (‖exponent t‖ / |k| ^ 2) * (x ^ (-(5 / 2 : ℝ)) / x ^ 2) := by ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hxpos]
      norm_num

theorem integrable_integrand {t k N : ℝ} (hN : 0 < N) :
    IntegrableOn (integrand t k) (Ioi N) := by
  have hc : ContinuousOn (integrand t k) (Ioi N) := by
    intro x hx
    exact (hasDerivAt_integrand (t := t) (k := k) (hN.trans hx)).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hN
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (norm_integrand (t := t) (k := k) (hN.trans hx)).le

theorem integrable_correction {t k N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N)
    (hk : 1 ≤ |k|) : IntegrableOn (correction t k) (Ioi N) := by
  have hNpos : 0 < N := by linarith
  have hc : ContinuousOn (correction t k) (Ioi N) := by
    intro x hx
    have hxpos : 0 < x := hNpos.trans hx
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    have hD := denominator_ne_zero ht (hN.trans hx.le) hk
    have hi := (hasDerivAt_integrand (t := t) (k := k) hxpos).continuousAt
    have hd := (hasDerivAt_denominator (t := t) (k := k) hxpos).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold correction
    exact (hi.mul continuousAt_const).div
      ((Complex.continuous_ofReal.continuousAt.pow 2).mul (hd.pow 2))
      (mul_ne_zero (pow_ne_zero 2 hxne) (pow_ne_zero 2 hD))
  have hi : IntegrableOn (fun x : ℝ => (‖exponent t‖ / |k| ^ 2) * x ^ (-(9 / 2 : ℝ))) (Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(9 / 2 : ℝ) < -1) hNpos).const_mul _
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact norm_correction_le ht (hN.trans hx.le) hk

theorem tendsto_primitive_zero {t k : ℝ} (ht : 2 ≤ t) (hk : 1 ≤ |k|) :
    Tendsto (primitive t k) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x : ℝ => x ^ (-(5 / 2 : ℝ)) / |k|)
  · filter_upwards [eventually_ge_atTop t] with x hx
    exact norm_primitive_le ht hx hk
  · have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).div_const |k|
    simpa using hh

theorem integral_identity {t k N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N)
    (hk : 1 ≤ |k|) :
    (∫ x in Ioi N, integrand t k x) =
      -primitive t k N - ∫ x in Ioi N, correction t k x := by
  have hNpos : 0 < N := by linarith
  have hi := integrable_integrand (t := t) (k := k) hNpos
  have hj := integrable_correction ht hN hk
  have hd (x : ℝ) (hx : x ∈ Ici N) :
      HasDerivAt (primitive t k) (integrand t k x + correction t k x) x :=
    hasDerivAt_primitive (hNpos.trans_le hx) (denominator_ne_zero ht (hN.trans hx) hk)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.add hj) (tendsto_primitive_zero ht hk)
  rw [integral_add hi hj, zero_sub] at hh
  exact eq_sub_of_add_eq hh

theorem norm_integral_correction_le {t k N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N)
    (hk : 1 ≤ |k|) :
    ‖∫ x in Ioi N, correction t k x‖ ≤
      (‖exponent t‖ / |k| ^ 2) * (N ^ (-(7 / 2 : ℝ)) / (7 / 2)) := by
  have hNpos : 0 < N := by linarith
  have hi : IntegrableOn (fun x : ℝ => (‖exponent t‖ / |k| ^ 2) * x ^ (-(9 / 2 : ℝ))) (Ioi N) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(9 / 2 : ℝ) < -1) hNpos).const_mul _
  have hh : ‖∫ x in Ioi N, correction t k x‖ ≤
      ∫ x in Ioi N, (‖exponent t‖ / |k| ^ 2) * x ^ (-(9 / 2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_correction_le ht (hN.trans hx.le) hk
  apply hh.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(9 / 2 : ℝ) < -1) hNpos]
  norm_num

theorem norm_integral_correction_le_three {t k N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N)
    (hk : 1 ≤ |k|) :
    ‖∫ x in Ioi N, correction t k x‖ ≤ 3 * N ^ (-(5 / 2 : ℝ)) / |k| := by
  have hNpos : 0 < N := by linarith
  have hkpos : 0 < |k| := by linarith
  have hsq : |k| ≤ |k| ^ 2 := by nlinarith
  have hw : ‖exponent t‖ ≤ 3 * N := (norm_exponent_le ht).trans (by linarith)
  have hc : ‖exponent t‖ / |k| ^ 2 ≤ (3 * N) / |k| :=
    (div_le_div_of_nonneg_left (norm_nonneg _) hkpos hsq).trans
      (div_le_div_of_nonneg_right hw (abs_nonneg k))
  have hp : N * N ^ (-(7 / 2 : ℝ)) = N ^ (-(5 / 2 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hNpos]
    norm_num
  calc
    ‖∫ x in Ioi N, correction t k x‖ ≤
        (‖exponent t‖ / |k| ^ 2) * (N ^ (-(7 / 2 : ℝ)) / (7 / 2)) :=
      norm_integral_correction_le ht hN hk
    _ ≤ ((3 * N) / |k|) * N ^ (-(7 / 2 : ℝ)) :=
      mul_le_mul hc (div_le_self (by positivity) (by norm_num)) (by positivity) (by positivity)
    _ = 3 * (N * N ^ (-(7 / 2 : ℝ))) / |k| := by ring
    _ = _ := by rw [hp]

theorem norm_tail_le {t k N : ℝ} (ht : 2 ≤ t) (hN : t ≤ N) (hk : 1 ≤ |k|) :
    ‖∫ x in Ioi N, integrand t k x‖ ≤ 4 * N ^ (-(5 / 2 : ℝ)) / |k| := by
  rw [integral_identity ht hN hk]
  calc
    ‖-primitive t k N - ∫ x in Ioi N, correction t k x‖ ≤
        ‖primitive t k N‖ + ‖∫ x in Ioi N, correction t k x‖ := by
      simpa only [norm_neg] using norm_sub_le (-primitive t k N) (∫ x in Ioi N, correction t k x)
    _ ≤ N ^ (-(5 / 2 : ℝ)) / |k| + 3 * N ^ (-(5 / 2 : ℝ)) / |k| :=
      add_le_add (norm_primitive_le ht hN hk) (norm_integral_correction_le_three ht hN hk)
    _ = _ := by ring

/-- A uniform nonstationary Fourier-tail estimate on the positive half-line. -/
theorem nonstationary_tail_bound : ∃ C : ℝ, 0 < C ∧
    ∀ t N : ℝ, 2 ≤ t → t ≤ N → ∀ k : ℤ, k ≠ 0 →
      IntegrableOn (fun x : ℝ =>
        Complex.exp (2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ)) *
          (x : ℂ) ^ (-(5 / 2 : ℂ) - I * t)) (Ioi N) ∧
      ‖∫ x : ℝ in Ioi N,
        Complex.exp (2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ)) *
          (x : ℂ) ^ (-(5 / 2 : ℂ) - I * t)‖ ≤
        C * N ^ (-(5 / 2 : ℝ)) / |(k : ℝ)| := by
  refine ⟨4, by norm_num, ?_⟩
  intro t N ht hN k hk
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have he : (fun x : ℝ =>
      Complex.exp (2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ)) *
        (x : ℂ) ^ (-(5 / 2 : ℂ) - I * t)) = integrand t (k : ℝ) := by
    funext x
    unfold integrand frequency exponent
    congr 2
    push_cast
    ring
  rw [he]
  exact ⟨integrable_integrand (by linarith : 0 < N), norm_tail_le ht hN hk'⟩

end DirichletWeylBound.NonstationaryTail
