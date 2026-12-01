module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ExponentialMeanSquare

open Complex MeasureTheory

noncomputable def wave (x t : ℝ) : ℂ := exp (I * (x : ℂ) * (t : ℂ))

theorem continuous_wave (x : ℝ) : Continuous (wave x) := by
  unfold wave
  fun_prop

theorem norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem wave_mul_conj (x y t : ℝ) :
    wave x t * starRingEnd ℂ (wave y t) = wave (x - y) t := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

theorem norm_integral_wave_le (A B x : ℝ) (hx : x ≠ 0) :
    ‖∫ t in A..B, wave x t‖ ≤ 2 / |x| := by
  have hc : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hx)
  rw [show (∫ t in A..B, wave x t) =
    (wave x B - wave x A) / (I * (x : ℂ)) by
      exact integral_exp_mul_complex hc]
  rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg x)
  calc
    ‖wave x B - wave x A‖ ≤ ‖wave x B‖ + ‖wave x A‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_wave, norm_wave]; norm_num

theorem integral_wave_zero (A B : ℝ) :
    (∫ t in A..B, wave 0 t) = (B - A : ℝ) := by
  simp [wave, intervalIntegral.integral_const]

variable {ι : Type*}

noncomputable def exponentialSum (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * wave (f n) t

theorem continuous_exponentialSum (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ) :
    Continuous (exponentialSum s a f) := by
  unfold exponentialSum
  exact continuous_finsetSum s (fun n _ => continuous_const.mul (continuous_wave _))

theorem norm_sq_expansion (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (t : ℝ) :
    (‖exponentialSum s a f t‖ ^ 2 : ℝ) =
      (∑ m ∈ s, ∑ n ∈ s,
        a m * starRingEnd ℂ (a n) * wave (f m - f n) t).re := by
  have h : ((‖exponentialSum s a f t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * starRingEnd ℂ (a n) * wave (f m - f n) t := by
    rw [Complex.sq_norm, ← Complex.mul_conj, exponentialSum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [map_mul, ← wave_mul_conj]
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

theorem mean_square_identity (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (A B : ℝ) :
    (∫ t in A..B, ‖exponentialSum s a f t‖ ^ 2) =
      ∑ m ∈ s, ∑ n ∈ s,
        (a m * starRingEnd ℂ (a n) * (∫ t in A..B, wave (f m - f n) t)).re := by
  simp_rw [norm_sq_expansion, Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n hn
      change (∫ x in A..B, RCLike.re (a m * starRingEnd ℂ (a n) * wave (f m - f n) x)) = _
      rw [intervalIntegral.intervalIntegral_re]
      · rw [intervalIntegral.integral_const_mul]
        rfl
      · exact (continuous_const.mul (continuous_wave _)).intervalIntegrable _ _
    · intro n hn
      exact (Complex.continuous_re.comp (continuous_const.mul (continuous_wave _))).intervalIntegrable _ _
  · intro m hm
    exact (continuous_finsetSum s fun n _ =>
      (Complex.continuous_re.comp (continuous_const.mul (continuous_wave _)))).intervalIntegrable _ _

theorem gram_entry_le (a b : ℂ) (x A B : ℝ) (hx : x ≠ 0) :
    (a * starRingEnd ℂ b * (∫ t in A..B, wave x t)).re ≤
      2 * ‖a‖ * ‖b‖ / |x| := by
  calc
    _ ≤ ‖a * starRingEnd ℂ b * (∫ t in A..B, wave x t)‖ := Complex.re_le_norm _
    _ = (‖a‖ * ‖b‖) * ‖∫ t in A..B, wave x t‖ := by simp
    _ ≤ (‖a‖ * ‖b‖) * (2 / |x|) :=
      mul_le_mul_of_nonneg_left (norm_integral_wave_le A B x hx) (by positivity)
    _ = _ := by ring

theorem gram_diagonal (a : ℂ) (A B : ℝ) :
    (a * starRingEnd ℂ a * (∫ t in A..B, wave 0 t)).re =
      (B - A) * ‖a‖ ^ 2 := by
  rw [integral_wave_zero, Complex.mul_conj]
  simp [Complex.sq_norm]
  ring

/-- An exact diagonal term with an explicit off-diagonal error; no asymptotic hypotheses. -/
theorem mean_square_le [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) (f : ι → ℝ)
    (hf : Set.InjOn f (s : Set ι)) (A B : ℝ) :
    (∫ t in A..B, ‖exponentialSum s a f t‖ ^ 2) ≤
      (B - A) * (∑ n ∈ s, ‖a n‖ ^ 2) +
        ∑ m ∈ s, ∑ n ∈ s.erase m, 2 * ‖a m‖ * ‖a n‖ / |f m - f n| := by
  rw [mean_square_identity]
  calc
    _ ≤ ∑ m ∈ s, ∑ n ∈ s,
        if m = n then (B - A) * ‖a m‖ ^ 2
          else 2 * ‖a m‖ * ‖a n‖ / |f m - f n| := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      by_cases hmn : m = n
      · subst n
        simp only [ite_true, sub_self]
        exact (gram_diagonal (a m) A B).le
      · rw [ite_eq_right hmn]
        exact gram_entry_le _ _ _ _ _ (sub_ne_zero.mpr (fun h => hmn (hf hm hn h)))
    _ = _ := by
      have hrow (m : ι) (hm : m ∈ s) :
          (∑ n ∈ s, if m = n then (B - A) * ‖a m‖ ^ 2
            else 2 * ‖a m‖ * ‖a n‖ / |f m - f n|) =
          (B - A) * ‖a m‖ ^ 2 +
            ∑ n ∈ s.erase m, 2 * ‖a m‖ * ‖a n‖ / |f m - f n| := by
        rw [← Finset.sum_erase_add _ _ hm]
        simp only [ite_true]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hn).1)]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.mul_sum]

/-- Finite symmetric nonnegative kernel estimate by its maximum row sum. -/
theorem symmetric_kernel_bound (s : Finset ι) (u : ι → ℝ) (d : ι → ι → ℝ) (R : ℝ)
    (hd : ∀ m ∈ s, ∀ n ∈ s, 0 ≤ d m n)
    (hsym : ∀ m ∈ s, ∀ n ∈ s, d m n = d n m)
    (hrow : ∀ m ∈ s, ∑ n ∈ s, d m n ≤ R) :
    (∑ m ∈ s, ∑ n ∈ s, 2 * u m * u n * d m n) ≤
      2 * R * ∑ m ∈ s, u m ^ 2 := by
  have hsecond : (∑ m ∈ s, ∑ n ∈ s, u n ^ 2 * d m n) =
      ∑ m ∈ s, ∑ n ∈ s, u m ^ 2 * d m n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [hsym n hn m hm]
  calc
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, (u m ^ 2 + u n ^ 2) * d m n := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u m - u n)]) (hd m hm n hn)
    _ = 2 * ∑ m ∈ s, u m ^ 2 * (∑ n ∈ s, d m n) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsecond]
      simp_rw [← Finset.mul_sum]
      ring
    _ ≤ 2 * ∑ m ∈ s, u m ^ 2 * R := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem mean_square_le_of_row_sum [DecidableEq ι] (s : Finset ι) (a : ι → ℂ)
    (f : ι → ℝ) (hf : Set.InjOn f (s : Set ι)) (R : ℝ)
    (hrow : ∀ m ∈ s, ∑ n ∈ s, 1 / |f m - f n| ≤ R) (A B : ℝ) :
    (∫ t in A..B, ‖exponentialSum s a f t‖ ^ 2) ≤
      (B - A + 2 * R) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have herase (m : ι) (hm : m ∈ s) :
      (∑ n ∈ s.erase m, 2 * ‖a m‖ * ‖a n‖ / |f m - f n|) =
      ∑ n ∈ s, 2 * ‖a m‖ * ‖a n‖ / |f m - f n| := by
    rw [← Finset.sum_erase_add _ _ hm]
    simp
  have hk := symmetric_kernel_bound s (fun n => ‖a n‖)
    (fun m n => 1 / |f m - f n|) R
    (fun m hm n hn => by positivity)
    (fun m hm n hn => by rw [abs_sub_comm]) hrow
  simp only [mul_one_div] at hk
  calc
    _ ≤ (B - A) * (∑ n ∈ s, ‖a n‖ ^ 2) +
        ∑ m ∈ s, ∑ n ∈ s.erase m, 2 * ‖a m‖ * ‖a n‖ / |f m - f n| :=
      mean_square_le s a f hf A B
    _ = (B - A) * (∑ n ∈ s, ‖a n‖ ^ 2) +
        ∑ m ∈ s, ∑ n ∈ s, 2 * ‖a m‖ * ‖a n‖ / |f m - f n| := by
      rw [Finset.sum_congr rfl herase]
    _ ≤ (B - A) * (∑ n ∈ s, ‖a n‖ ^ 2) + 2 * R * (∑ n ∈ s, ‖a n‖ ^ 2) :=
      add_le_add le_rfl hk
    _ = _ := by ring

end DirichletWeylBound.ExponentialMeanSquare
