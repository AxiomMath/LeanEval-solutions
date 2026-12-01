module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Filter Set Finset
open scoped Topology

namespace Submission.GammaRatio

/-- The logarithmic factor in Euler's product for the vertical Gamma norm. -/
noncomputable def logFactor (t x : ℝ) : ℝ := Real.log (1 + t ^ 2 / x ^ 2)

lemma logFactor_nonneg (t x : ℝ) : 0 ≤ logFactor t x := by
  apply Real.log_nonneg
  have : 0 ≤ t ^ 2 / x ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

lemma hasDerivAt_logFactor (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logFactor t) (-2 * t ^ 2 / (x * (x ^ 2 + t ^ 2))) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
  have hsum : x ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hlog : 1 + t ^ 2 / x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hd := ((hasDerivAt_const x (1 : ℝ)).add
    ((hasDerivAt_const x (t ^ 2)).div ((hasDerivAt_id x).pow 2) hx2)).log hlog
  convert hd using 1
  · rfl
  · dsimp
    norm_num
    field_simp

lemma convexOn_logFactor (t : ℝ) : ConvexOn ℝ (Ioi 0) (logFactor t) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (logFactor t) x :=
    fun x hx ↦ (hasDerivAt_logFactor t hx).differentiableAt
  apply MonotoneOn.convexOn_of_deriv (D := Ioi 0) (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableWithinAt)
  intro x hx y hy hxy
  have hx0 : 0 < x := interior_subset hx
  have hy0 : 0 < y := interior_subset hy
  rw [(hasDerivAt_logFactor t hx0).deriv, (hasDerivAt_logFactor t hy0).deriv]
  have hxy2 : x ^ 2 ≤ y ^ 2 := sq_le_sq₀ hx0.le hy0.le |>.2 hxy
  have hden : x * (x ^ 2 + t ^ 2) ≤ y * (y ^ 2 + t ^ 2) :=
    mul_le_mul hxy (by linarith [hxy2]) (by positivity) hy0.le
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2 * t ^ 2 by positivity)
    (show 0 < x * (x ^ 2 + t ^ 2) by positivity) hden
  calc
    -2 * t ^ 2 / (x * (x ^ 2 + t ^ 2)) = -(2 * t ^ 2 / (x * (x ^ 2 + t ^ 2))) := by ring
    _ ≤ -(2 * t ^ 2 / (y * (y ^ 2 + t ^ 2))) := neg_le_neg hdiv
    _ = _ := by ring

/-- One step of the logarithmic Euler-product tail telescopes against the preceding unit step. -/
lemma logFactor_shift_le {t x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    logFactor t (x + 1) - logFactor t (x + 1 + δ) ≤
      δ * (logFactor t x - logFactor t (x + 1)) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  have hs := (convexOn_logFactor t).slope_mono_adjacent hx
    (show x + 1 + δ ∈ Ioi (0 : ℝ) by change 0 < x + 1 + δ; positivity)
    (show x < x + 1 by linarith) (show x + 1 < x + 1 + δ by linarith)
  have hd : x + 1 + δ - (x + 1) = δ := by ring
  rw [show x + 1 - x = 1 by ring, div_one, hd] at hs
  have hh := (le_div_iff₀ hδ).1 hs
  nlinarith

lemma logFactor_initial_shift_le {t a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    logFactor t a - logFactor t (a + δ) ≤ 2 * δ / a := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  have hs := (convexOn_logFactor t).le_slope_of_hasDerivAt ha
    (show a + δ ∈ Ioi (0 : ℝ) by change 0 < a + δ; positivity) (by linarith)
    (hasDerivAt_logFactor t ha)
  simp only [slope_def_field, add_sub_cancel_left] at hs
  have hh := (le_div_iff₀ hδ).1 hs
  have hden : 0 < a * (a ^ 2 + t ^ 2) := by positivity
  have hquot : 2 * t ^ 2 / (a * (a ^ 2 + t ^ 2)) ≤ 2 / a := by
    apply (div_le_div_iff₀ hden ha).2
    nlinarith [sq_nonneg a]
  have hh' := mul_le_mul_of_nonneg_right hquot hδ.le
  have hneg : -2 * t ^ 2 / (a * (a ^ 2 + t ^ 2)) = -(2 * t ^ 2 / (a * (a ^ 2 + t ^ 2))) := by ring
  rw [hneg] at hh
  calc
    logFactor t a - logFactor t (a + δ) ≤ (2 * t ^ 2 / (a * (a ^ 2 + t ^ 2))) * δ := by
      linarith only [hh]
    _ ≤ 2 / a * δ := hh'
    _ = 2 * δ / a := by ring

lemma sum_logFactor_shift_le {t a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (N : ℕ) :
    (∑ k ∈ range (N + 1), (logFactor t (a + k) - logFactor t (a + δ + k))) ≤
      2 * δ / a + δ * logFactor t a := by
  have htail : (∑ k ∈ range N,
      (logFactor t (a + (k + 1)) - logFactor t (a + δ + (k + 1)))) ≤
      δ * (logFactor t a - logFactor t (a + N)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h := logFactor_shift_le (t := t) (show 0 < a + N by positivity) hδ
      push_cast
      have harg : a + ↑N + 1 + δ = a + δ + (↑N + 1) := by ring
      rw [harg] at h
      simp only [add_assoc] at h ih ⊢
      nlinarith
  rw [sum_range_succ']
  have hfirst := logFactor_initial_shift_le (t := t) ha hδ
  have hlast := mul_nonneg hδ (logFactor_nonneg t (a + N))
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  linarith

lemma norm_GammaSeq_sq (a t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 =
      ((N : ℝ) ^ a * N.factorial) ^ 2 /
        ∏ k ∈ range (N + 1), ((a + k) ^ 2 + t ^ 2) := by
  rw [Complex.GammaSeq, norm_div, norm_mul, norm_prod, div_pow, ← Finset.prod_pow]
  congr 1
  · simp [Complex.norm_natCast_cpow_of_pos hN]
  · apply Finset.prod_congr rfl
    intro k hk
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring

lemma GammaSeq_norm_normalized {a : ℝ} (ha : 0 < a) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 *
        Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) =
      ‖Complex.GammaSeq (a : ℂ) N‖ ^ 2 := by
  have hzero := norm_GammaSeq_sq a 0 hN
  simp only [Complex.ofReal_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at hzero
  rw [norm_GammaSeq_sq a t hN, hzero]
  have he : Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) =
      ∏ k ∈ range (N + 1), (1 + t ^ 2 / (a + k) ^ 2) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k hk
    exact Real.exp_log (by positivity)
  have hp : (∏ k ∈ range (N + 1), ((a + k) ^ 2 + t ^ 2)) =
      (∏ k ∈ range (N + 1), (a + k) ^ 2) *
        Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) := by
    rw [he, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    have hne : (a + (k : ℝ)) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
  rw [hp, ← div_div, div_mul_cancel₀ _ (Real.exp_ne_zero _)]

lemma GammaSeq_ratio_sq_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖Complex.GammaSeq (((a + δ : ℝ) : ℂ) + I * t) N‖ ^ 2 *
        ‖Complex.GammaSeq (a : ℂ) N‖ ^ 2 ≤
      Real.exp (2 * δ / a + δ * logFactor t a) *
        ‖Complex.GammaSeq ((a + δ : ℝ) : ℂ) N‖ ^ 2 *
        ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 := by
  have h1 := GammaSeq_norm_normalized ha t hN
  have h2 := GammaSeq_norm_normalized (show 0 < a + δ by positivity) t hN
  have he := Real.exp_le_exp.mpr (sum_logFactor_shift_le (t := t) ha hδ N)
  rw [Finset.sum_sub_distrib, Real.exp_sub] at he
  have hi :
      ‖Complex.GammaSeq (((a + δ : ℝ) : ℂ) + I * t) N‖ ^ 2 *
          ‖Complex.GammaSeq (a : ℂ) N‖ ^ 2 =
        (Real.exp (∑ k ∈ range (N + 1), logFactor t (a + k)) /
          Real.exp (∑ k ∈ range (N + 1), logFactor t (a + δ + k))) *
          ‖Complex.GammaSeq ((a + δ : ℝ) : ℂ) N‖ ^ 2 *
          ‖Complex.GammaSeq ((a : ℂ) + I * t) N‖ ^ 2 := by
    rw [← h1, ← h2]
    field_simp
  rw [hi]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (sq_nonneg _)

lemma Gamma_ratio_sq_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (t : ℝ) :
    ‖Complex.Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ ^ 2 * ‖Complex.Gamma (a : ℂ)‖ ^ 2 ≤
      Real.exp (2 * δ / a + δ * logFactor t a) *
        ‖Complex.Gamma ((a + δ : ℝ) : ℂ)‖ ^ 2 * ‖Complex.Gamma ((a : ℂ) + I * t)‖ ^ 2 := by
  have hlim (z : ℂ) := (Complex.GammaSeq_tendsto_Gamma z).norm.pow 2
  apply le_of_tendsto_of_tendsto
    ((hlim (((a + δ : ℝ) : ℂ) + I * t)).mul (hlim (a : ℂ)))
    (((hlim ((a + δ : ℝ) : ℂ)).const_mul _).mul (hlim ((a : ℂ) + I * t)))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact GammaSeq_ratio_sq_le ha hδ t hN

lemma Gamma_ratio_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (t : ℝ) :
    ‖Complex.Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ * ‖Complex.Gamma (a : ℂ)‖ ≤
      Real.exp (δ / a + δ * logFactor t a / 2) *
        ‖Complex.Gamma ((a + δ : ℝ) : ℂ)‖ * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  simp only [mul_pow]
  rw [← Real.exp_nat_mul]
  convert Gamma_ratio_sq_le ha hδ t using 1
  congr 3
  ring

lemma real_Gamma_ratio_compact : ∃ K : ℝ, 1 ≤ K ∧
    ∀ a b : ℝ, a ∈ Icc (1 / 8 : ℝ) 2 → b ∈ Icc (1 / 8 : ℝ) 2 →
      ‖Complex.Gamma (b : ℂ)‖ ≤ K * ‖Complex.Gamma (a : ℂ)‖ := by
  have hg : ContinuousOn Real.Gamma (Ioi 0) := by
    intro x hx
    change 0 < x at hx
    apply (Real.differentiableAt_Gamma ?_).continuousAt.continuousWithinAt
    intro n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.1)
      (Icc (1 / 8 : ℝ) 2 ×ˢ Icc (1 / 8 : ℝ) 2) := by
    apply hg.comp continuous_fst.continuousOn
    intro p hp
    change 0 < p.1
    linarith [hp.1.1]
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.2)
      (Icc (1 / 8 : ℝ) 2 ×ˢ Icc (1 / 8 : ℝ) 2) := by
    apply hg.comp continuous_snd.continuousOn
    intro p hp
    change 0 < p.2
    linarith [hp.2.1]
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma p.1 / Real.Gamma p.2)
      (Icc (1 / 8 : ℝ) 2 ×ˢ Icc (1 / 8 : ℝ) 2) := by
    apply hnum.div hden
    intro p hp
    exact (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne'
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro a b ha hb
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hGa := Real.Gamma_pos_of_pos ha0
  have hGb := Real.Gamma_pos_of_pos hb0
  have hk := (hK (b, a) ⟨hb, ha⟩).trans (le_max_right 1 K)
  dsimp only at hk
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hGb hGa), div_le_iff₀ hGa] at hk
  simpa [Complex.Gamma_ofReal, Real.norm_eq_abs, abs_of_pos hGa, abs_of_pos hGb] using hk

lemma exp_ratio_factor_le {a δ : ℝ} (ha : (1 / 8 : ℝ) ≤ a)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4) (t : ℝ) :
    Real.exp (δ / a + δ * logFactor t a / 2) ≤
      (8 * Real.exp 2) * (1 + |t|) ^ δ := by
  have ha0 : 0 < a := by linarith
  have hH : 0 < 1 + |t| := by positivity
  have hda : δ / a ≤ 2 := (div_le_iff₀ ha0).2 (by linarith)
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ a ^ 2 := (sq_le_sq₀ (by positivity) ha0.le).2 ha
  have hprod := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  have ht : t ^ 2 / a ^ 2 ≤ 64 * t ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha0)).2
    nlinarith
  have hb : 1 + t ^ 2 / a ^ 2 ≤ (8 * (1 + |t|)) ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hlog : logFactor t a ≤ 2 * Real.log (8 * (1 + |t|)) := by
    have h := Real.log_le_log (by positivity : 0 < 1 + t ^ 2 / a ^ 2) hb
    rw [Real.log_pow] at h
    exact h
  have he : δ / a + δ * logFactor t a / 2 ≤
      2 + Real.log (8 * (1 + |t|)) * δ := by
    have hm := mul_le_mul_of_nonneg_left hlog hδ
    nlinarith
  calc
    _ ≤ Real.exp (2 + Real.log (8 * (1 + |t|)) * δ) := Real.exp_le_exp.mpr he
    _ = Real.exp 2 * (8 * (1 + |t|)) ^ δ := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]
    _ = Real.exp 2 * (8 ^ δ * (1 + |t|) ^ δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hH.le]
    _ ≤ Real.exp 2 * (8 * (1 + |t|) ^ δ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hH.le _)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
        (show δ ≤ 1 by linarith)
      simpa using h
    _ = _ := by ring

/-- The required uniform ratio bound, with the sharp proportional exponent `D = 1`. -/
theorem exists_uniform_Gamma_ratio : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ a δ t : ℝ, (1 / 8 : ℝ) ≤ a → a ≤ 1 → 0 ≤ δ → δ ≤ 1 / 4 →
      ‖Complex.Gamma (((a + δ : ℝ) : ℂ) + I * t)‖ ≤
        C * (1 + |t|) ^ (D * δ) * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hKbound⟩ := real_Gamma_ratio_compact
  refine ⟨8 * Real.exp 2 * K, 1, by positivity, by norm_num, ?_⟩
  intro a δ t ha ha' hδ hδ'
  have ha0 : 0 < a := by linarith
  have hGa : 0 < ‖Complex.Gamma (a : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha0))
  have hk := hKbound a (a + δ) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
  have he := exp_ratio_factor_le ha hδ hδ' t
  have hg := Gamma_ratio_le ha0 hδ t
  simp only [one_mul]
  apply le_of_mul_le_mul_right _ hGa
  calc
    _ ≤ Real.exp (δ / a + δ * logFactor t a / 2) *
        ‖Complex.Gamma ((a + δ : ℝ) : ℂ)‖ * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := hg
    _ ≤ ((8 * Real.exp 2) * (1 + |t|) ^ δ) *
        (K * ‖Complex.Gamma (a : ℂ)‖) * ‖Complex.Gamma ((a : ℂ) + I * t)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul he hk (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Submission.GammaRatio
