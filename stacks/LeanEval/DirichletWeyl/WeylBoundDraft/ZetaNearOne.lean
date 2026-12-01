module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaTruncation
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZetaNearOne
open Complex ZetaTruncation

/-- Harmonic comparison on a line just to the left of one. -/
theorem norm_partialSum_le (N : ℕ) (c t : ℝ) (hc : 0 ≤ c) :
    ‖partialSum N ((1-c : ℝ) + I*(t : ℂ))‖ ≤
      (N : ℝ)^c * (1 + Real.log N) := by
  have hb : ‖partialSum N ((1-c : ℝ) + I*(t : ℂ))‖ ≤
      ∑ n ∈ Finset.Icc 1 N, (N : ℝ)^c * (1 / (n : ℝ)) := by
    unfold partialSum
    apply norm_sum_le_of_le
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have he : 1 / (n : ℝ)^(1-c) = (n : ℝ)^c * (1 / (n : ℝ)) := by
      rw [Real.rpow_sub hn0, Real.rpow_one]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn0.le (by exact_mod_cast hnN) hc) (by positivity)
  have hsum : (∑ n ∈ Finset.Icc 1 N, (N : ℝ)^c * (1 / (n : ℝ))) =
      (N : ℝ)^c * (harmonic N : ℝ) := by
    rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [hsum] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity))

/-- The exact truncation estimate retains the genuine near-pole denominator. -/
theorem norm_zeta_le (N : ℕ) (hN : 1 ≤ N) (c t : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ‖riemannZeta ((1-c : ℝ) + I*(t : ℂ))‖ ≤
      (N : ℝ)^c * (1 + Real.log N) +
      (N : ℝ)^c / ‖((1-c : ℝ) : ℂ) + I*(t : ℂ) - 1‖ +
      (1+|t|) * ((N : ℝ)^(-(1-c)) / (1-c)) := by
  let s : ℂ := (1-c : ℝ) + I*(t : ℂ)
  have hsre : s.re = 1-c := by simp [s]
  have hs : 0 < s.re := by rw [hsre]; linarith
  have hs1 : s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp [hsre] at hr
    linarith
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsnorm : ‖s‖ ≤ 1+|t| := by
    have h := norm_add_le (((1-c : ℝ) : ℂ)) (I*(t : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_I, one_mul,
      abs_of_pos (by linarith : 0 < 1-c)] at h
    dsimp [s]
    linarith
  have hpole : ‖(N : ℂ)^(1-s)/(s-1)‖ = (N : ℝ)^c/‖s-1‖ := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
    congr 2
    simp [s]
  change ‖riemannZeta s‖ ≤ _
  rw [zeta_truncation hN hs hs1]
  calc
    _ ≤ (‖partialSum N s‖ + ‖(N : ℂ)^(1-s)/(s-1)‖) + ‖s*remainder N s‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [hpole, norm_mul]
      exact add_le_add (add_le_add (norm_partialSum_le N c t hc.le) le_rfl)
        (mul_le_mul hsnorm (by simpa [hsre] using norm_remainder_le hn0 hs)
          (norm_nonneg _) (by positivity))

/-- The distance from the fixed line to the actual pole is at least c. -/
theorem pole_distance_le (c t : ℝ) (hc : 0 ≤ c) :
    c ≤ ‖((1-c : ℝ) : ℂ) + I*(t : ℂ) - 1‖ := by
  have h := Complex.abs_re_le_norm ((((1-c : ℝ) : ℂ) + I*(t : ℂ) - 1))
  simpa [abs_of_nonneg hc] using h

/-- Uniform small power growth on a fixed line to the left of one.
The constant depends on c; no uniformity as c tends to zero is asserted. -/
theorem exists_bound (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      ‖riemannZeta ((1-c : ℝ) + I*(t : ℂ))‖ ≤ K*(1+|t|)^(2*c) := by
  let B : ℝ := 1 + 2/c + 1/(1-c)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B*2^(2*c), by positivity, ?_⟩
  intro t
  let N : ℕ := ⌈|t|⌉₊+1
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hn1
  have hlarge : 1+|t| ≤ (N : ℝ) := by
    have h := Nat.le_ceil |t|
    dsimp [N]
    push_cast
    linarith
  have hsmall : (N : ℝ) ≤ 2*(1+|t|) := by
    have h := Nat.ceil_lt_add_one (abs_nonneg t)
    dsimp [N]
    push_cast
    linarith [abs_nonneg t]
  have hp : 1 ≤ (N : ℝ)^c := Real.one_le_rpow hn1 hc.le
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ)^c/c := Real.log_le_rpow_div hn0.le hc
  have htail : (1+|t|) * ((N : ℝ)^(-(1-c))/(1-c)) ≤ (N : ℝ)^c/(1-c) := by
    calc
      _ ≤ (N : ℝ) * ((N : ℝ)^(-(1-c))/(1-c)) := by gcongr
      _ = (N : ℝ)^c/(1-c) := by
        rw [← mul_div_assoc]
        congr 1
        calc
          _ = (N : ℝ)^(1 : ℝ) * (N : ℝ)^(-(1-c)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring
  have hpole : (N : ℝ)^c / ‖((1-c : ℝ) : ℂ)+I*(t : ℂ)-1‖ ≤ (N : ℝ)^c/c :=
    div_le_div_of_nonneg_left (by positivity) hc (pole_distance_le c t hc.le)
  have hb : (N : ℝ)^c * (1+Real.log N) + (N : ℝ)^c/c + (N : ℝ)^c/(1-c) ≤
      B*(N : ℝ)^(2*c) := by
    have hpow : (N : ℝ)^(2*c) = ((N : ℝ)^c)^2 := by
      rw [← Real.rpow_mul_natCast hn0.le]
      congr 1
      ring
    rw [hpow]
    have hb1 : 1 + Real.log (N : ℝ) + 1/c + 1/(1-c) ≤ B*(N : ℝ)^c := by
      have hconst : 1 + 1/c + 1/(1-c) ≤ (1 + 1/c + 1/(1-c))*(N : ℝ)^c :=
        le_mul_of_one_le_right (by positivity) hp
      calc
        _ ≤ (1 + 1/c + 1/(1-c))*(N : ℝ)^c + (N : ℝ)^c/c := by linarith
        _ = _ := by dsimp [B]; ring
    have hh := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ (N : ℝ)^c by positivity)
    have e1 : (N : ℝ)^c * (1+Real.log N) + (N : ℝ)^c/c + (N : ℝ)^c/(1-c) =
        (N : ℝ)^c * (1 + Real.log (N : ℝ) + 1/c + 1/(1-c)) := by ring
    have e2 : (N : ℝ)^c * (B * (N : ℝ)^c) = B * ((N : ℝ)^c)^2 := by ring
    rw [e1]; rw [e2] at hh; exact hh
  calc
    _ ≤ (N : ℝ)^c * (1+Real.log N) + (N : ℝ)^c/c + (N : ℝ)^c/(1-c) :=
      (norm_zeta_le N hN c t hc hc1).trans (add_le_add (add_le_add le_rfl hpole) htail)
    _ ≤ B*(N : ℝ)^(2*c) := hb
    _ ≤ B*(2*(1+|t|))^(2*c) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

end DirichletWeylBound.ZetaNearOne
