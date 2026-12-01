module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentDefinitions
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaLineOne

open Complex ZetaTruncation

/-- The line-one partial sum is bounded by the harmonic sum. -/
theorem norm_partialSum_le (N : ℕ) (u : ℝ) :
    ‖partialSum N (1 + I * (u : ℂ))‖ ≤ 1 + Real.log (N : ℝ) := by
  have hnorm : ‖partialSum N (1 + I * (u : ℂ))‖ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
    unfold partialSum
    apply norm_sum_le_of_le
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hn).1; omega)]
    simp
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [hsum] at hnorm
  exact hnorm.trans (harmonic_le_one_add_log N)

/-- First-order Euler truncation on the line one, with its pole term explicit. -/
theorem norm_zeta_line_one_le (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : u ≠ 0) :
    ‖riemannZeta (1 + I * (u : ℂ))‖ ≤
      1 + Real.log (N : ℝ) + 1 / |u| + (1 + |u|) / N := by
  let s : ℂ := 1 + I * (u : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsre : s.re = 1 := by simp [s]
  have hs : 0 < s.re := by rw [hsre]; norm_num
  have hs1 : s ≠ 1 := by
    intro he
    have him := congrArg Complex.im he
    simp [s] at him
    exact hu him
  have hsnorm : ‖s‖ ≤ 1 + |u| := by
    simpa [s, norm_mul] using norm_add_le (1 : ℂ) (I * (u : ℂ))
  have hrem : ‖remainder N s‖ ≤ 1 / (N : ℝ) := by
    simpa [hsre, Real.rpow_neg_one, one_div] using norm_remainder_le hN0 hs
  have hpole : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ = 1 / |u| := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
    simp [s]
  change ‖riemannZeta s‖ ≤ _
  rw [zeta_truncation hN hs hs1]
  calc
    _ ≤ ‖partialSum N s + (N : ℂ) ^ (1 - s) / (s - 1)‖ + ‖s * remainder N s‖ := norm_sub_le _ _
    _ ≤ (‖partialSum N s‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖) + ‖s * remainder N s‖ := by
      exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (1 + Real.log (N : ℝ) + 1 / |u|) + (1 + |u|) * (1 / (N : ℝ)) := by
      rw [hpole, norm_mul]
      exact add_le_add (add_le_add (norm_partialSum_le N u) le_rfl)
        (mul_le_mul hsnorm hrem (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- A logarithmic bound uniform in both signs of the height. -/
theorem norm_zeta_line_one_log (u : ℝ) (hu : u ≠ 0) :
    ‖riemannZeta (1 + I * (u : ℂ))‖ ≤ 4 + Real.log (1 + |u|) + 1 / |u| := by
  let N : ℕ := ⌈|u|⌉₊ + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlarge : 1 + |u| ≤ (N : ℝ) := by
    have h := Nat.le_ceil |u|
    dsimp [N]
    push_cast
    linarith
  have hsmall : (N : ℝ) ≤ 2 * (1 + |u|) := by
    have h := Nat.ceil_lt_add_one (abs_nonneg u)
    dsimp [N]
    push_cast
    linarith [abs_nonneg u]
  have hlog : Real.log (N : ℝ) ≤ 2 + Real.log (1 + |u|) := by
    have h := Real.log_le_log hN0 hsmall
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : 1 + |u| ≠ 0)] at h
    have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
    linarith
  have htail : (1 + |u|) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr hlarge
  have h := norm_zeta_line_one_le N hN u hu
  linarith

/-- The Eisenstein factor cancels the line-one pole after squaring. -/
theorem weighted_zeta_line_one_log (u : ℝ) :
    eisensteinWeight u * ‖riemannZeta (1 + I * (u : ℂ))‖ ^ 2 ≤
      2 * (4 + Real.log (1 + |u|)) ^ 2 + 2 := by
  by_cases hu : u = 0
  · subst u
    norm_num [eisensteinWeight]
  have hlog : 0 ≤ Real.log (1 + |u|) := Real.log_nonneg (by linarith [abs_nonneg u])
  have huabs : 0 < |u| := abs_pos.mpr hu
  have hnorm := norm_zeta_line_one_log u hu
  have hz : |u| * ‖riemannZeta (1 + I * (u : ℂ))‖ ≤ |u| * (4 + Real.log (1 + |u|)) + 1 := by
    calc
      _ ≤ |u| * (4 + Real.log (1 + |u|) + 1 / |u|) := mul_le_mul_of_nonneg_left hnorm huabs.le
      _ = _ := by field_simp
  have hsq : (|u| * ‖riemannZeta (1 + I * (u : ℂ))‖) ^ 2 ≤
      2 * (|u| * (4 + Real.log (1 + |u|))) ^ 2 + 2 := by
    have h0 : 0 ≤ |u| * ‖riemannZeta (1 + I * (u : ℂ))‖ := by positivity
    have h1 : 0 ≤ |u| * (4 + Real.log (1 + |u|)) + 1 := by positivity
    have hh := (sq_le_sq₀ h0 h1).mpr hz
    nlinarith [sq_nonneg (|u| * (4 + Real.log (1 + |u|)) - 1)]
  unfold eisensteinWeight
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
  calc
    _ = (|u| * ‖riemannZeta (1 + I * (u : ℂ))‖) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ 2 * (|u| * (4 + Real.log (1 + |u|))) ^ 2 + 2 := hsq
    _ ≤ _ := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg u, sq_nonneg (4 + Real.log (1 + |u|))]

/-- Arbitrarily small power growth of the regularized zeta denominator. -/
theorem regularized_zeta_line_one_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      eisensteinWeight u * ‖riemannZeta (1 + I * (u : ℂ))‖ ^ 2 ≤ C * (1 + |u|) ^ η := by
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C : ℝ := 2 * (4 + 1 / δ) ^ 2 + 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u
  let H : ℝ := 1 + |u|
  let P : ℝ := H ^ δ
  have hH : 1 ≤ H := by dsimp [H]; linarith [abs_nonneg u]
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hP : 1 ≤ P := Real.one_le_rpow hH hδ.le
  have hlog : Real.log H ≤ P / δ := Real.log_le_rpow_div hH0.le hδ
  have hlog0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have hB : 4 + Real.log H ≤ (4 + 1 / δ) * P := by
    have h4 : 4 ≤ 4 * P := by linarith
    calc
      _ ≤ 4 * P + P / δ := by linarith
      _ = _ := by ring
  have hBsq : (4 + Real.log H) ^ 2 ≤ (4 + 1 / δ) ^ 2 * P ^ 2 := by
    calc
      _ ≤ ((4 + 1 / δ) * P) ^ 2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hB
      _ = _ := by ring
  have hP2 : P ^ 2 = H ^ η := by
    dsimp [P]
    rw [← Real.rpow_mul_natCast hH0.le]
    congr 1
    dsimp [δ]
    ring
  have hpow : 1 ≤ H ^ η := Real.one_le_rpow hH hη.le
  have hw := weighted_zeta_line_one_log u
  change eisensteinWeight u * ‖riemannZeta (1 + I * (u : ℂ))‖ ^ 2 ≤ C * H ^ η
  change eisensteinWeight u * ‖riemannZeta (1 + I * (u : ℂ))‖ ^ 2 ≤ 2 * (4 + Real.log H) ^ 2 + 2 at hw
  rw [hP2] at hBsq
  dsimp [C]
  nlinarith

end DirichletWeylBound.ZetaLineOne

