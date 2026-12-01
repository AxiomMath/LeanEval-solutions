module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaRatio
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Filter Set Finset
open scoped Topology

namespace Submission.GammaVerticalShift

open Submission.GammaRatio

/-- The positive Cauchy-kernel sum is bounded uniformly in its height and length. -/
theorem cauchy_kernel_sum_le {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t : ℝ) (N : ℕ) :
    (∑ k ∈ range (N + 1), |t| / ((a + k) ^ 2 + t ^ 2)) ≤ 12 := by
  have ha0 : 0 < a := by linarith
  have hanti : AntitoneOn (fun x : ℝ => |t| / (|t| ^ 2 + x ^ 2)) (Icc a (a + N)) := by
    intro x hx y hy hxy
    apply div_le_div_of_nonneg_left (abs_nonneg t) (by have : 0 < x := lt_of_lt_of_le ha0 hx.1; positivity)
    have hx0 : 0 ≤ x := ha0.le.trans hx.1
    have hy0 : 0 ≤ y := ha0.le.trans hy.1
    exact add_le_add le_rfl ((sq_le_sq₀ hx0 hy0).mpr hxy)
  have htail := hanti.sum_le_integral
  rw [integral_div_sq_add_sq] at htail
  have harctan : Real.arctan ((a + (N : ℝ)) / |t|) - Real.arctan (a / |t|) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((a + (N : ℝ)) / |t|),
      Real.neg_pi_div_two_lt_arctan (a / |t|)]
  have hfirst : |t| / (a ^ 2 + t ^ 2) ≤ 1 / a := by
    apply (div_le_div_iff₀ (by positivity : 0 < a ^ 2 + t ^ 2) ha0).mpr
    nlinarith [sq_nonneg (a - |t|), sq_abs t]
  have hia : 1 / a ≤ 8 := (div_le_iff₀ ha0).mpr (by linarith)
  rw [sum_range_succ']
  simp only [Nat.cast_zero, add_zero]
  have hsum : (∑ k ∈ range N, |t| / ((a + ((k + 1 : ℕ) : ℝ)) ^ 2 + t ^ 2)) ≤ Real.pi := by
    simpa only [sq_abs, add_comm (t ^ 2)] using htail.trans harctan
  linarith [Real.pi_lt_four]

/-- Differentiate one Euler-product logarithmic factor in the vertical variable. -/
theorem hasDerivAt_logFactor_vertical {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun u : ℝ => logFactor u x) (2 * t / (x ^ 2 + t ^ 2)) t := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hlog : 1 + t ^ 2 / x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hd := ((hasDerivAt_const t (1 : ℝ)).add
    (((hasDerivAt_id t).pow 2).div_const (x ^ 2))).log hlog
  convert hd using 1
  · rfl
  · dsimp
    norm_num
    field_simp

/-- The finite logarithmic Euler product has a uniformly bounded derivative. -/
theorem logFactor_sum_deriv_bound {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t : ℝ) (N : ℕ) :
    |∑ k ∈ range (N + 1), 2 * t / ((a + k) ^ 2 + t ^ 2)| ≤ 24 := by
  calc
    _ ≤ ∑ k ∈ range (N + 1), |2 * t / ((a + k) ^ 2 + t ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = 2 * ∑ k ∈ range (N + 1), |t| / ((a + k) ^ 2 + t ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (a + (k : ℝ)) ^ 2 + t ^ 2)]
      ring
    _ ≤ 24 := by linarith [cauchy_kernel_sum_le ha t N]

/-- Uniform vertical Lipschitz control of the finite logarithmic Euler product. -/
theorem logFactor_sum_lipschitz {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t v : ℝ) (N : ℕ) :
    |(∑ k ∈ range (N + 1), logFactor (t + v) (a + k)) -
      (∑ k ∈ range (N + 1), logFactor t (a + k))| ≤ 24 * |v| := by
  have hd (u : ℝ) : HasDerivAt (fun w : ℝ => ∑ k ∈ range (N + 1), logFactor w (a + k))
      (∑ k ∈ range (N + 1), 2 * u / ((a + k) ^ 2 + u ^ 2)) u := by
    apply HasDerivAt.fun_sum
    intro k hk
    apply hasDerivAt_logFactor_vertical
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (Set.univ : Set ℝ)) (C := 24)
    (fun u _ => (hd u).differentiableAt)
    (fun u _ => by rw [(hd u).deriv, Real.norm_eq_abs]; exact logFactor_sum_deriv_bound ha u N)
    (convex_univ) (Set.mem_univ t) (Set.mem_univ (t + v))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h

/-- The normalized finite Euler products obey the uniform vertical estimate. -/
theorem GammaSeq_vertical_shift_sq {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t v : ℝ)
    {N : ℕ} (hN : 0 < N) :
    ‖Complex.GammaSeq ((a : ℂ) + I * ((t + v : ℝ) : ℂ)) N‖ ^ 2 ≤
      Real.exp (24 * |v|) * ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hnorm := (GammaSeq_norm_normalized ha0 (t + v) hN).trans
    (GammaSeq_norm_normalized ha0 t hN).symm
  have hdiff := (abs_le.mp (logFactor_sum_lipschitz ha t v N)).1
  have he : Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) ≤
      Real.exp (24 * |v|) * Real.exp (∑ k ∈ range (N + 1), logFactor (t + v) (a + k)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  apply le_of_mul_le_mul_right _
    (Real.exp_pos (∑ k ∈ range (N + 1), logFactor (t + v) (a + k)))
  calc
    _ = ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 *
        Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) := hnorm
    _ ≤ ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 *
        (Real.exp (24 * |v|) * Real.exp (∑ k ∈ range (N + 1), logFactor (t + v) (a + k))) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

/-- Pass the finite Euler-product estimate to the actual Gamma function. -/
theorem Gamma_vertical_shift_sq {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t v : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ^ 2 ≤
      Real.exp (24 * |v|) * ‖Complex.Gamma ((a : ℂ) + I * t)‖ ^ 2 := by
  apply le_of_tendsto_of_tendsto
    ((Complex.GammaSeq_tendsto_Gamma ((a : ℂ) + I * ((t + v : ℝ) : ℂ))).norm.pow 2)
    (((Complex.GammaSeq_tendsto_Gamma ((a : ℂ) + I * t)).norm.pow 2).const_mul _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact GammaSeq_vertical_shift_sq ha t v hN

/-- A universal vertical-shift bound, valid for the entire half-plane `a ≥ 1/8`. -/
theorem Gamma_vertical_shift {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t v : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ≤
      Real.exp (12 * |v|) * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← Real.exp_nat_mul]
  have h2 : ((2 : ℕ) : ℝ) * (12 * |v|) = 24 * |v| := by push_cast; ring
  rw [h2]
  exact Gamma_vertical_shift_sq ha t v

/-- The logarithm of the actual Gamma norm is uniformly Lipschitz in the vertical variable. -/
theorem Gamma_log_norm_lipschitz {a : ℝ} (ha : (1 / 8 : ℝ) ≤ a) (t v : ℝ) :
    |Real.log ‖Complex.Gamma ((a : ℂ) + I * ((t + v : ℝ) : ℂ))‖ -
      Real.log ‖Complex.Gamma ((a : ℂ) + I * t)‖| ≤ 12 * |v| := by
  have hpos (u : ℝ) : 0 < ‖Complex.Gamma ((a : ℂ) + I * u)‖ := by
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    linarith
  have hupper := Real.log_le_log (hpos (t + v)) (Gamma_vertical_shift ha t v)
  rw [Real.log_mul (Real.exp_ne_zero _) (hpos t).ne', Real.log_exp] at hupper
  have hback := Gamma_vertical_shift ha (t + v) (-v)
  simp only [add_neg_cancel_right, abs_neg] at hback
  have hlower := Real.log_le_log (hpos t) hback
  rw [Real.log_mul (Real.exp_ne_zero _) (hpos (t + v)).ne', Real.log_exp] at hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The vertical Gamma estimate on the compact real-part strip required by GL1 weights. -/
theorem exists_uniform_Gamma_vertical_shift : ∃ K : ℝ, 0 < K ∧
    ∀ a t v : ℝ, (1 / 8 : ℝ) ≤ a → a ≤ 2 →
      ‖Complex.Gamma ((a : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ≤
        Real.exp (K * |v|) * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
  exact ⟨12, by norm_num, fun _ t v ha _ => Gamma_vertical_shift ha t v⟩

/-- A simultaneous horizontal and vertical shift estimate for Gamma weight ratios. -/
theorem exists_uniform_Gamma_complex_shift : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ a δ t v : ℝ, (1 / 8 : ℝ) ≤ a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 / 4 →
      ‖Complex.Gamma (((a + δ : ℝ) : ℂ) + I * ((t + v : ℝ) : ℂ))‖ ≤
        C * (1 + |t|) ^ (D * δ) * Real.exp (12 * |v|) *
          ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
  obtain ⟨C, D, hC, hD, hbound⟩ := exists_uniform_Gamma_ratio
  refine ⟨C, D, hC, hD, ?_⟩
  intro a δ t v ha ha' hδ hδ'
  calc
    _ ≤ Real.exp (12 * |v|) * ‖Complex.Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ :=
      Gamma_vertical_shift (by linarith) t v
    _ ≤ Real.exp (12 * |v|) *
        (C * (1 + |t|) ^ (D * δ) * ‖Complex.Gamma ((a : ℂ) + I * t)‖) :=
      mul_le_mul_of_nonneg_left (hbound a δ t ha ha' hδ hδ') (Real.exp_pos _).le
    _ = _ := by ring

end Submission.GammaVerticalShift
