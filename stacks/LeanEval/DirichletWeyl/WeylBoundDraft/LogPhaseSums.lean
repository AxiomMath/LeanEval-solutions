module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.SecondDerivative

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LogPhaseSums

open Complex Set Filter
open scoped Topology

noncomputable def e (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * (LogPhase.phase t n : ℂ))

theorem e_eq_phase (t : ℝ) (n : ℕ) : e t n = KusminLandau.phase (LogPhase.phase t n) := by
  unfold e KusminLandau.phase
  congr 1
  push_cast
  ring

theorem norm_e (t : ℝ) (n : ℕ) : ‖e t n‖ = 1 := by
  rw [e_eq_phase]
  exact KusminLandau.norm_phase _

theorem hasDerivAt_deriv_phase (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (LogPhase.phase t)) (LogPhase.phaseSecond t x) x := by
  have he : deriv (LogPhase.phase t) =ᶠ[𝓝 x] LogPhase.phaseFirst t := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (LogPhase.hasDerivAt_phase t hy).deriv
  exact he.hasDerivAt_iff.mpr (LogPhase.hasDerivAt_phaseFirst t hx)

theorem hasDerivAt_deriv_difference (t : ℝ) {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) :
    HasDerivAt (deriv (LogPhase.phaseDifference t h)) (LogPhase.differenceSecond t h x) x := by
  have he : deriv (LogPhase.phaseDifference t h) =ᶠ[𝓝 x] LogPhase.differenceFirst t h := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (LogPhase.hasDerivAt_phaseDifference t hh hy).deriv
  exact he.hasDerivAt_iff.mpr (LogPhase.hasDerivAt_differenceFirst t hh hx)

/-- A common normalization for the square-root terms in the second derivative test. -/
theorem sqrt_scale_bound {u M c L : ℝ} (hu : 0 < u) (hM : 0 < M)
    (hc : 1 ≤ c) (hc' : c ≤ 256) (_hL : 0 ≤ L) (hLM : L ≤ M) :
    L * Real.sqrt (u / (c * M ^ 2)) + 1 / Real.sqrt (u / (c * M ^ 2)) ≤
      16 * (Real.sqrt u + M / Real.sqrt u) := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsc : 1 ≤ Real.sqrt c := by
    simpa using Real.sqrt_le_sqrt hc
  have hsc' : Real.sqrt c ≤ 16 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  have hsc0 : 0 < Real.sqrt c := by linarith
  have he : Real.sqrt (u / (c * M ^ 2)) = Real.sqrt u / (Real.sqrt c * M) := by
    rw [Real.sqrt_div hu.le, Real.sqrt_mul (by linarith : 0 ≤ c), Real.sqrt_sq hM.le]
  rw [he]
  have hfirst : L * (Real.sqrt u / (Real.sqrt c * M)) ≤ Real.sqrt u := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hsc0 hM)).mpr
    have hh : L ≤ Real.sqrt c * M := hLM.trans (by nlinarith)
    nlinarith
  have hsecond : 1 / (Real.sqrt u / (Real.sqrt c * M)) ≤ 16 * (M / Real.sqrt u) := by
    rw [one_div_div]
    have hh := mul_le_mul_of_nonneg_right hsc' hM.le
    calc
      _ ≤ (16 * M) / Real.sqrt u := div_le_div_of_nonneg_right hh hs.le
      _ = _ := by ring
  nlinarith [Real.sqrt_nonneg u]

/-- The exponential associated with a shifted phase is its correlation. -/
theorem correlation_eq_phase (t : ℝ) (n h : ℕ) :
    e t (n + h) * starRingEnd ℂ (e t n) =
      KusminLandau.phase (LogPhase.phaseDifference t h n) := by
  rw [e_eq_phase, e_eq_phase, ← SecondDerivative.phase_neg]
  unfold KusminLandau.phase
  rw [← Complex.exp_add]
  congr 1
  simp only [LogPhase.phaseDifference, Nat.cast_add]
  push_cast
  ring

/-- Uniform cancellation on every subinterval of a dyadic block. -/
theorem sum_bound {t : ℝ} (ht : 0 < t) {M a b : ℕ} (hM : 1 ≤ M)
    (hMa : M ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M) :
    ‖∑ n ∈ Finset.Ioc a b, e t n‖ ≤
      20000 * (Real.sqrt t + (M : ℝ) / Real.sqrt t) := by
  by_cases he : a = b
  · subst b
    simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    positivity
  have hab' : a + 1 ≤ b := by omega
  have hMr : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by positivity
  have hmem {x : ℝ} (hx : x ∈ Icc ((a + 1 : ℕ) : ℝ) ((b : ℝ) + 1)) :
      x ∈ Icc (M : ℝ) (3 * M) := by
    have ha : (M : ℝ) ≤ a := by exact_mod_cast hMa
    have hb' : (b : ℝ) ≤ 2 * M := by exact_mod_cast hb
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  have hxpos {x : ℝ} (hx : x ∈ Icc ((a + 1 : ℕ) : ℝ) ((b : ℝ) + 1)) : 0 < x :=
    lt_of_lt_of_le hM0 (hmem hx).1
  let μ := t / (18 * Real.pi * (M : ℝ) ^ 2)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hs := SecondDerivative.second_derivative_bound (LogPhase.phase t) hab' hμ
    (by norm_num : (1 : ℝ) ≤ 9)
    (fun x hx => (LogPhase.hasDerivAt_phase t (hxpos hx)).differentiableAt)
    (fun x hx => (hasDerivAt_deriv_phase t (hxpos hx)).differentiableAt)
    (fun x hx => by
      rw [(hasDerivAt_deriv_phase t (hxpos hx)).deriv]
      have hh := LogPhase.phaseSecond_bounds ht.le hMr (hmem hx)
      refine ⟨hh.1, hh.2.trans_eq ?_⟩
      dsimp [μ]
      ring)
  have hI : Finset.Icc (a + 1) b = Finset.Ioc a b := by ext n; simp
  simp only [hI, ← e_eq_phase, Nat.cast_add, Nat.cast_one] at hs
  have hlen : (b : ℝ) - (a + 1) + 1 ≤ M := by
    have ha : (M : ℝ) ≤ a := by exact_mod_cast hMa
    have hb' : (b : ℝ) ≤ 2 * M := by exact_mod_cast hb
    linarith
  have hlen0 : 0 ≤ (b : ℝ) - (a + 1) + 1 := by
    have ha : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hscale := sqrt_scale_bound ht hM0
    (by nlinarith [Real.pi_gt_three] : 1 ≤ 18 * Real.pi)
    (by nlinarith [Real.pi_lt_four] : 18 * Real.pi ≤ 256) hlen0 hlen
  change _ ≤ 16 * (Real.sqrt t + (M : ℝ) / Real.sqrt t) at hscale
  calc
    _ ≤ 16 * (9 + 1) * (((b : ℝ) - (a + 1) + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := hs
    _ ≤ 16 * (9 + 1) * (16 * (Real.sqrt t + (M : ℝ) / Real.sqrt t)) := by
      exact mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ ≤ _ := by
      nlinarith [Real.sqrt_nonneg t, div_nonneg (show 0 ≤ (M : ℝ) by positivity) (Real.sqrt_nonneg t)]

/-- Uniform shifted correlation bound, including empty shifted intervals. -/
theorem correlation_bound {t : ℝ} (ht : 0 < t) {M K h : ℕ} (hM : 1 ≤ M)
    (hMK : M ≤ K) (hK : K ≤ 2 * M) (hh : 1 ≤ h) (hhM : h ≤ M) :
    ‖∑ n ∈ Finset.Ioc M (K - h), e t (n + h) * starRingEnd ℂ (e t n)‖ ≤
      20000 * (Real.sqrt (t * h / M) + Real.sqrt ((M : ℝ) ^ 3 / (t * h))) := by
  by_cases hemp : K - h ≤ M
  · rw [Finset.Ioc_eq_empty_of_le hemp, Finset.sum_empty, norm_zero]
    positivity
  have hMN : M + 1 ≤ K - h := by omega
  have hMr : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : 0 < (M : ℝ) := by positivity
  have hhr : 0 < (h : ℝ) := by positivity
  have hhMr : (h : ℝ) ≤ M := by exact_mod_cast hhM
  have hmem {x : ℝ} (hx : x ∈ Icc ((M + 1 : ℕ) : ℝ) (((K - h : ℕ) : ℝ) + 1)) :
      x ∈ Icc (M : ℝ) (3 * M) := by
    have hkn : K - h ≤ 2 * M := by omega
    have hkr : ((K - h : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast hkn
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  have hxpos {x : ℝ} (hx : x ∈ Icc ((M + 1 : ℕ) : ℝ) (((K - h : ℕ) : ℝ) + 1)) : 0 < x :=
    lt_of_lt_of_le hM0 (hmem hx).1
  let μ := t * h / (64 * Real.pi * (M : ℝ) ^ 3)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hs := SecondDerivative.second_derivative_bound_neg (LogPhase.phaseDifference t h)
    hMN hμ (by norm_num : (1 : ℝ) ≤ 64)
    (fun x hx => (LogPhase.hasDerivAt_phaseDifference t hhr.le (hxpos hx)).differentiableAt)
    (fun x hx => (hasDerivAt_deriv_difference t hhr.le (hxpos hx)).differentiableAt)
    (fun x hx => by
      rw [(hasDerivAt_deriv_difference t hhr.le (hxpos hx)).deriv]
      have hb := LogPhase.neg_differenceSecond_bounds ht.le hMr hhr.le hhMr (hmem hx)
      have he : t * h / (Real.pi * (M : ℝ) ^ 3) = 64 * μ := by dsimp [μ]; ring
      rw [he] at hb
      change μ ≤ _ ∧ _ ≤ 64 * μ at hb
      constructor <;> linarith [hb.1, hb.2])
  have hI : Finset.Icc (M + 1) (K - h) = Finset.Ioc M (K - h) := by ext n; simp
  simp only [hI, ← correlation_eq_phase, Nat.cast_add, Nat.cast_one] at hs
  have hlen : ((K - h : ℕ) : ℝ) - ((M : ℝ) + 1) + 1 ≤ M := by
    have hk : ((K - h : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast (show K-h ≤ 2*M by omega)
    linarith
  have hlen0 : 0 ≤ ((K - h : ℕ) : ℝ) - ((M : ℝ) + 1) + 1 := by
    have hk : (M : ℝ) ≤ ((K - h : ℕ) : ℝ) := by exact_mod_cast (show M ≤ K-h by omega)
    linarith
  have hu : 0 < t * h / (M : ℝ) := by positivity
  have hscale := sqrt_scale_bound hu hM0
    (by nlinarith [Real.pi_gt_three] : 1 ≤ 64 * Real.pi)
    (by nlinarith [Real.pi_lt_four] : 64 * Real.pi ≤ 256) hlen0 hlen
  have hμeq : t * h / (M : ℝ) / (64 * Real.pi * (M : ℝ) ^ 2) = μ := by dsimp [μ]; ring
  rw [hμeq] at hscale
  have he : (M : ℝ) / Real.sqrt (t * h / M) = Real.sqrt ((M : ℝ) ^ 3 / (t * h)) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ t * h)]
    rw [Real.sqrt_div (by positivity : 0 ≤ (M : ℝ) ^ 3)]
    have hsM : Real.sqrt ((M : ℝ) ^ 3) = M * Real.sqrt M := by
      rw [show (M : ℝ) ^ 3 = M ^ 2 * M by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hM0.le]
    rw [hsM]
    field_simp
  rw [he] at hscale
  calc
    _ ≤ 16 * (64 + 1) * ((((K-h : ℕ) : ℝ) - ((M : ℝ) + 1) + 1) * Real.sqrt μ + 1 / Real.sqrt μ) := hs
    _ ≤ 16 * (64 + 1) * (16 * (Real.sqrt (t * h / M) + Real.sqrt ((M : ℝ) ^ 3 / (t * h)))) := by
      exact mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg (t * h / M), Real.sqrt_nonneg ((M : ℝ) ^ 3 / (t * h))]

/-- The initial dyadic partial-sum version. -/
theorem block_sum_bound {t : ℝ} (ht : 0 < t) {M K : ℕ} (hM : 1 ≤ M)
    (hMK : M ≤ K) (hK : K ≤ 2 * M) :
    ‖∑ n ∈ Finset.Ioc M K, e t n‖ ≤
      20000 * (Real.sqrt t + (M : ℝ) / Real.sqrt t) :=
  sum_bound ht hM le_rfl hMK hK

/-- Real-power normalization for the differencing optimizer. -/
theorem correlation_bound_rpow {t : ℝ} (ht : 0 < t) {M K h : ℕ} (hM : 1 ≤ M)
    (hMK : M ≤ K) (hK : K ≤ 2 * M) (hh : 1 ≤ h) (hhM : h ≤ M) :
    ‖∑ n ∈ Finset.Ioc M (K - h), e t (n + h) * starRingEnd ℂ (e t n)‖ ≤
      20000 * ((t * h / M) ^ (1 / 2 : ℝ) + ((M : ℝ) ^ 3 / (t * h)) ^ (1 / 2 : ℝ)) := by
  simpa only [Real.sqrt_eq_rpow] using correlation_bound ht hM hMK hK hh hhM

end DirichletWeylBound.LogPhaseSums
