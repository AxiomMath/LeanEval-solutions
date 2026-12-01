module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CharacterLineOne

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def headCoeff (N : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ≤ N then χ n else 0
noncomputable def headPrefix (N : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, headCoeff N χ n
noncomputable def partialSum (N : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℂ) ^ s
noncomputable def tailIntegral (N : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi (N : ℝ), (characterPrefix χ x - characterPrefix χ N) * (x : ℂ) ^ (-(s + 1))

theorem sum_cutoff {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m N : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, if n ≤ N then f n else 0) = ∑ n ∈ Finset.Icc 1 (min m N), f n := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
  omega

omit [NeZero q] in
theorem headPrefix_eq (N : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    headPrefix N χ x = characterPrefix χ (min ⌊x⌋₊ N : ℕ) := by
  simp only [headPrefix, headCoeff, characterPrefix, Nat.floor_natCast]
  exact sum_cutoff _ _ _

omit [NeZero q] in
theorem headPrefix_eq_of_le (N : ℕ) (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : x ≤ N) :
    headPrefix N χ x = characterPrefix χ x := by
  rw [headPrefix_eq]
  have hh : ⌊x⌋₊ ≤ N := by simpa using Nat.floor_mono hx
  simp only [min_eq_left hh, characterPrefix, Nat.floor_natCast]

omit [NeZero q] in
theorem headPrefix_eq_of_ge (N : ℕ) (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : (N : ℝ) ≤ x) :
    headPrefix N χ x = characterPrefix χ N := by
  rw [headPrefix_eq]
  have hh : N ≤ ⌊x⌋₊ := by simpa using Nat.floor_mono hx
  rw [min_eq_right hh]

theorem norm_headPrefix_le (N : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) :
    ‖headPrefix N χ x‖ ≤ q := by
  rw [headPrefix_eq]
  exact norm_characterPrefix_le_modulus χ hχ _

omit [NeZero q] in
/-- A finite head has an exact Abel-integral representation on the positive half-plane. -/
theorem partialSum_eq_integral (N : ℕ) (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    partialSum N χ s = s * ∫ x : ℝ in Set.Ioi 1, headPrefix N χ x * (x : ℂ) ^ (-(s + 1)) := by
  have hhead : LSeries (headCoeff N χ) s = partialSum N χ s := by
    unfold LSeries partialSum
    rw [tsum_eq_sum (s := Finset.Icc 1 N) ?_]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)]
      simp only [headCoeff, ite_eq_left (Finset.mem_Icc.mp hn).2]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hnN : ¬n ≤ N := by simp only [Finset.mem_Icc] at hn; omega
        simp [LSeries.term_of_ne_zero hn0, headCoeff, hnN]
  rw [← hhead]
  apply LSeries_eq_mul_integral' (headCoeff N χ) (r := 0) le_rfl hs
  refine isBigO_iff.mpr ⟨(N : ℝ), Eventually.of_forall fun n => ?_⟩
  have hn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ‖headCoeff N χ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  simp only [Real.rpow_zero, norm_one, mul_one]
  calc
    _ = ∑ k ∈ Finset.Icc 1 (min n N), ‖χ k‖ := by
      simp only [headCoeff, apply_ite norm, norm_zero]
      exact sum_cutoff _ _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 (min n N), (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (min n N : ℝ) := by simp
    _ ≤ N := by exact_mod_cast min_le_right n N

/-- Absolute integrability of the finite-head Abel integral. -/
theorem integrable_head_integrand (N : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => headPrefix N χ x * (x : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hlocal : LocallyIntegrableOn (headPrefix N χ) (Set.Ioi 0) := by
    have h := locallyIntegrableOn_mul_sum_Icc (headCoeff N χ) (m := 1) (a := 0)
      le_rfl ((locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn (Set.Ici 0))
    have h' : LocallyIntegrableOn (headPrefix N χ) (Set.Ici 0) := by
      change LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, headCoeff N χ k) (Set.Ici 0)
      simpa only [one_mul] using h
    exact h'.mono_set Set.Ioi_subset_Ici_self
  have htop : headPrefix N χ =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨(q : ℝ), Eventually.of_forall fun x => ?_⟩
    simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using norm_headPrefix_le N χ hχ x
  have hzero : headPrefix N χ =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [ht] with x hx
    simp [headPrefix, Nat.floor_eq_zero.mpr hx]
  have hm := mellinConvergent_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    hlocal htop (by simpa using hs) hzero (by simp only [neg_re]; linarith)
  have hm' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) • headPrefix N χ x)
      (Set.Ioi 1) := hm.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  convert hm' using 1
  ext x
  rw [smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]

/-- The truncation tail is absolutely integrable on the positive half-plane. -/
theorem integrable_tail (N : ℕ) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (characterPrefix χ x - characterPrefix χ N) *
      (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
  have hi := (integrable_abel_integrand χ hχ hs).sub (integrable_head_integrand N χ hχ hs)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (hi.mono_set (Set.Ioi_subset_Ioi hNr)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  dsimp only [Pi.sub_apply]
  rw [headPrefix_eq_of_ge N χ hx.le]
  ring

/-- Exact finite truncation for the genuine analytically continued L-function. -/
theorem LFunction_truncation (N : ℕ) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = partialSum N χ s + s * tailIntegral N χ s := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : (∫ x : ℝ in Set.Ioi 1, characterPrefix χ x * (x : ℂ) ^ (-(s + 1))) -
      (∫ x : ℝ in Set.Ioi 1, headPrefix N χ x * (x : ℂ) ^ (-(s + 1))) = tailIntegral N χ s := by
    rw [← integral_sub (integrable_abel_integrand χ hχ hs) (integrable_head_integrand N χ hχ hs)]
    have hcut : (∫ x : ℝ in Set.Ioi 1, characterPrefix χ x * (x : ℂ) ^ (-(s + 1)) -
        headPrefix N χ x * (x : ℂ) ^ (-(s + 1))) =
        ∫ x : ℝ in Set.Ioi (N : ℝ), characterPrefix χ x * (x : ℂ) ^ (-(s + 1)) -
          headPrefix N χ x * (x : ℂ) ^ (-(s + 1)) := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (Set.Ioi_subset_Ioi hNr)
      apply Eventually.of_forall
      intro x hx
      rw [headPrefix_eq_of_le N χ (not_lt.mp hx.2), sub_self]
    rw [hcut]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [headPrefix_eq_of_ge N χ hx.le]
    ring
  rw [LFunction_eq_abelLFunction χ hχ hs, abelLFunction, mellin_characterPrefix_eq_integral,
    partialSum_eq_integral N χ hs, ← he]
  ring

/-- Quantitative bound on the integral remaining after finite truncation. -/
theorem norm_tailIntegral_le (N : ℕ) (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖tailIntegral N χ s‖ ≤ (2 * (q : ℝ)) * (N : ℝ) ^ (-s.re) / s.re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi : IntegrableOn (fun x : ℝ => (2 * (q : ℝ)) * x ^ (-s.re - 1)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN0).const_mul _
  have hp : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi (N : ℝ)),
      ‖(characterPrefix χ x - characterPrefix χ N) * (x : ℂ) ^ (-(s + 1))‖ ≤
        (2 * (q : ℝ)) * x ^ (-s.re - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN0.trans hx)]
    have hb : ‖characterPrefix χ x - characterPrefix χ N‖ ≤ 2 * (q : ℝ) := by
      have ht := norm_sub_le (characterPrefix χ x) (characterPrefix χ N)
      linarith [norm_characterPrefix_le_modulus χ hχ x, norm_characterPrefix_le_modulus χ hχ N]
    have he : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (hN0.trans hx).le _)
  have heval : (∫ x : ℝ in Set.Ioi (N : ℝ), (2 * (q : ℝ)) * x ^ (-s.re - 1)) =
      (2 * (q : ℝ)) * (N : ℝ) ^ (-s.re) / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN0,
      show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
    ring
  exact (norm_integral_le_of_norm_le hi hp).trans_eq heval

/-- Truncation error with the linear vertical factor. -/
theorem norm_LFunction_sub_partialSum_le (N : ℕ) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s - partialSum N χ s‖ ≤
      2 * (q : ℝ) * ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by
  rw [LFunction_truncation N hN χ hχ hs, add_sub_cancel_left, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_tailIntegral_le N hN χ hχ hs) (norm_nonneg s)).trans_eq (by ring)

omit [NeZero q] in
/-- The line-one finite sum is bounded by a harmonic sum. -/
theorem norm_partialSum_line_one (N : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖partialSum N χ (1 + I * (u : ℂ))‖ ≤ 1 + Real.log (N : ℝ) := by
  have hnorm : ‖partialSum N χ (1 + I * (u : ℂ))‖ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
    unfold partialSum
    apply norm_sum_le_of_le
    intro n hn
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Icc.mp hn).1; omega)]
    simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
      sub_zero, add_zero, Real.rpow_one]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg n)
  have hsum : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  rw [hsum] at hnorm
  exact hnorm.trans (harmonic_le_one_add_log N)

/-- Uniform logarithmic growth on the line one for every nonprincipal character. -/
theorem norm_LFunction_line_one_log (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (u : ℝ) :
    ‖χ.LFunction (1 + I * (u : ℂ))‖ ≤ 5 + Real.log ((q : ℝ) * (1 + |u|)) := by
  let Q : ℝ := (q : ℝ) * (1 + |u|)
  let N : ℕ := ⌈Q⌉₊
  let s : ℂ := 1 + I * (u : ℂ)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (Nat.cast_nonneg q) (abs_nonneg u)]
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hQN : Q ≤ (N : ℝ) := Nat.le_ceil Q
  have hN : 1 ≤ N := by exact_mod_cast hQ.trans hQN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNupper : (N : ℝ) ≤ 2 * Q := by
    have hh := Nat.ceil_lt_add_one hQ0.le
    dsimp [N]
    linarith
  have hlog : Real.log (N : ℝ) ≤ 2 + Real.log Q := by
    have hh := Real.log_le_log hN0 hNupper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hQ0.ne'] at hh
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  have hsre : s.re = 1 := by simp [s]
  have hs : 0 < s.re := by rw [hsre]; norm_num
  have hsnorm : ‖s‖ ≤ 1 + |u| := by
    simpa [s, norm_mul] using norm_add_le (1 : ℂ) (I * (u : ℂ))
  have htail : ‖χ.LFunction s - partialSum N χ s‖ ≤ 2 := by
    have ht := norm_LFunction_sub_partialSum_le N hN χ hχ hs
    simp only [hsre, Real.rpow_neg_one, div_one] at ht
    calc
      _ ≤ 2 * (q : ℝ) * ‖s‖ / N := ht.trans_eq (by ring)
      _ ≤ 2 * Q / N := by
        apply div_le_div_of_nonneg_right ?_ hN0.le
        calc
          _ ≤ 2 * (q : ℝ) * (1 + |u|) := mul_le_mul_of_nonneg_left hsnorm (by positivity)
          _ = _ := by dsimp [Q]; ring
      _ ≤ 2 := (div_le_iff₀ hN0).mpr (by linarith)
  have hpartial := norm_partialSum_line_one N χ u
  have hz := norm_add_le (χ.LFunction s - partialSum N χ s) (partialSum N χ s)
  rw [sub_add_cancel] at hz
  change ‖χ.LFunction s‖ ≤ 5 + Real.log Q
  change ‖partialSum N χ s‖ ≤ 1 + Real.log (N : ℝ) at hpartial
  linarith

/-- Arbitrarily small power growth on the line one, uniformly in conductor and height. -/
theorem character_line_one_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ u : ℝ, ‖χ.LFunction (1 + I * (u : ℂ))‖ ≤ C * ((q : ℝ) * (1 + |u|)) ^ η := by
  refine ⟨5 + 1 / η, by positivity, ?_⟩
  intro q _ χ hχ u
  let Q : ℝ := (q : ℝ) * (1 + |u|)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (Nat.cast_nonneg q) (abs_nonneg u)]
  have hp : 1 ≤ Q ^ η := Real.one_le_rpow hQ hη.le
  have hl : Real.log Q ≤ Q ^ η / η := Real.log_le_rpow_div (by linarith) hη
  calc
    _ ≤ 5 + Real.log Q := norm_LFunction_line_one_log χ hχ u
    _ ≤ 5 * Q ^ η + Q ^ η / η := by linarith
    _ = _ := by ring

end DirichletWeylBound.CharacterLineOne

