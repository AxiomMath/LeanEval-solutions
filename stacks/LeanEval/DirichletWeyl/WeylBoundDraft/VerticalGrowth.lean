module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def characterPrefix (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, χ k

/-- A nonprincipal character sums to zero over every full period. -/
theorem character_sum_period (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ k ∈ Finset.range q, χ ((n + k : ℕ) : ZMod q)) = 0 := by
  have he : ∑ k : ZMod q, χ ((n : ZMod q) + k) = 0 := by
    calc
      (∑ k : ZMod q, χ ((n : ZMod q) + k)) = ∑ k : ZMod q, χ k :=
        Fintype.sum_equiv (Equiv.addLeft (n : ZMod q)) _ _ (fun _ => rfl)
      _ = 0 := χ.sum_eq_zero_of_ne_one hχ
  rw [← Fin.sum_univ_eq_sum_range]
  have hcast (i : Fin q) : ZMod.finEquiv q i = (i : ℕ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact (Fin.cast_val_eq_self i).symm
  have hh := ((ZMod.finEquiv q).toEquiv.sum_comp (fun k => χ ((n : ZMod q) + k))).trans he
  change (∑ i : Fin q, χ ((n : ZMod q) + ZMod.finEquiv q i)) = 0 at hh
  simpa only [hcast, Nat.cast_add] using hh

/-- The partial sums of a nonprincipal character are bounded by its modulus. -/
theorem norm_characterPrefix_le_modulus (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (x : ℝ) : ‖characterPrefix χ x‖ ≤ (q : ℝ) := by
  let P : ℕ → ℂ := fun n => ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod q)
  have hper : Function.Periodic P q := by
    intro n
    dsimp [P]
    rw [Finset.sum_range_add]
    have hz : (∑ k ∈ Finset.range q, χ ((n + k + 1 : ℕ) : ZMod q)) = 0 := by
      simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1] using
        character_sum_period χ hχ (n + 1)
    rw [hz, add_zero]
  have hprefix : characterPrefix χ x = P ⌊x⌋₊ := by
    unfold characterPrefix P
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    change (∑ k ∈ Finset.range (⌊x⌋₊ + 1 - 1), χ ((1 + k : ℕ) : ZMod q)) = _
    simp only [Nat.add_sub_cancel, add_comm 1]
  rw [hprefix, ← hper.map_mod_nat]
  calc
    ‖P (⌊x⌋₊ % q)‖ ≤ ∑ k ∈ Finset.range (⌊x⌋₊ % q), ‖χ ((k + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊x⌋₊ % q), (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (⌊x⌋₊ % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt ⌊x⌋₊ (NeZero.pos q)).le

omit [NeZero q] in
/-- Floor-indexed character prefixes are locally integrable. -/
theorem locallyIntegrableOn_characterPrefix (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (characterPrefix χ) (Set.Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc (fun k : ℕ => χ k) (m := 1) (a := 0)
    le_rfl ((locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn (Set.Ici 0))
  have h' : LocallyIntegrableOn (characterPrefix χ) (Set.Ici 0) := by
    change LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) (Set.Ici 0)
    simpa only [one_mul] using h
  exact h'.mono_set Set.Ioi_subset_Ici_self

omit [NeZero q] in
theorem characterPrefix_eq_zero_of_lt_one (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : x < 1) : characterPrefix χ x = 0 := by
  simp [characterPrefix, Nat.floor_eq_zero.mpr hx]

theorem characterPrefix_isBigO_top (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    characterPrefix χ =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨(q : ℝ), Filter.Eventually.of_forall fun x => ?_⟩
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using
    norm_characterPrefix_le_modulus χ hχ x

omit [NeZero q] in
theorem characterPrefix_isBigO_zero (χ : DirichletCharacter ℂ q) (b : ℝ) :
    characterPrefix χ =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht] with x hx
  simp only [characterPrefix_eq_zero_of_lt_one χ hx, norm_zero, zero_mul, le_refl]

noncomputable def abelLFunction (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * mellin (characterPrefix χ) (-s)

theorem differentiableAt_abelLFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (abelLFunction χ) s := by
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := 0)
    (b := -s.re - 1) (locallyIntegrableOn_characterPrefix χ)
    (characterPrefix_isBigO_top χ hχ) (by simpa using hs)
    (characterPrefix_isBigO_zero χ (-s.re - 1)) (by simp only [neg_re]; linarith)
  exact differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)

omit [NeZero q] in
theorem mellin_characterPrefix_eq_integral (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (characterPrefix χ) (-s) =
      ∫ t : ℝ in Set.Ioi 1, characterPrefix χ t * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have heq : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (-s - 1) • characterPrefix χ t) =
      ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s - 1) • characterPrefix χ t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
    intro hmem
    have ht1 : t < 1 := lt_of_le_of_ne (not_lt.mp hmem.2) ht
    simp only [characterPrefix_eq_zero_of_lt_one χ ht1, smul_zero]
  rw [heq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]

theorem LFunction_eq_abelLFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) : χ.LFunction s = abelLFunction χ s := by
  let S : Set ℂ := {s | 0 < s.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected S := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have htwo : (2 : ℂ) ∈ S := by norm_num [S]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := abelLFunction χ) ?_ ?_ hpc htwo ?_ hs
  · exact DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiable_LFunction hχ z).differentiableWithinAt) hS
  · exact DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_abelLFunction χ hχ hz).differentiableWithinAt) hS
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) => ?_)
    · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (by norm_num : 1 < (2 : ℂ).re)
    · rw [DirichletCharacter.LFunction_eq_LSeries χ hz, abelLFunction,
        mellin_characterPrefix_eq_integral]
      apply LSeries_eq_mul_integral (fun n : ℕ => χ n) (r := 0) le_rfl (by linarith)
        (χ.LSeriesSummable_of_one_lt_re hz)
      refine isBigO_iff.mpr ⟨(q : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
      have hn := norm_characterPrefix_le_modulus χ hχ (n : ℝ)
      simpa only [characterPrefix, Nat.floor_natCast, Real.rpow_zero, norm_one, mul_one] using hn

/-- The Abel integral is genuinely absolutely integrable on the positive half-plane. -/
theorem integrable_abel_integrand (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => characterPrefix χ t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hm := mellinConvergent_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    (locallyIntegrableOn_characterPrefix χ) (characterPrefix_isBigO_top χ hχ)
    (by simpa using hs) (characterPrefix_isBigO_zero χ (-s.re - 1))
    (by simp only [neg_re]; linarith)
  have hm' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • characterPrefix χ t)
      (Set.Ioi 1) := hm.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  convert hm' using 1
  ext t
  rw [smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]

/-- A conductor-dependent polynomial bound throughout every positive right half-plane. -/
theorem norm_LFunction_le_modulus_mul_norm_div (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / σ := by
  have hi : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-σ - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) zero_lt_one).const_mul _
  have hp : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 1),
      ‖characterPrefix χ t * (t : ℂ) ^ (-(s + 1))‖ ≤ (q : ℝ) * t ^ (-σ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    apply mul_le_mul (norm_characterPrefix_le_modulus χ hχ t)
      (Real.rpow_le_rpow_of_exponent_le ht.le ?_)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Nat.cast_nonneg q)
    simp only [neg_re, add_re, one_re]
    linarith
  have heval : (∫ t : ℝ in Set.Ioi 1, (q : ℝ) * t ^ (-σ - 1)) = (q : ℝ) / σ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) zero_lt_one,
      show -σ - 1 + 1 = -σ by ring]
    simp only [Real.one_rpow, neg_div_neg_eq, one_div]
    ring
  have hn := norm_integral_le_of_norm_le hi hp
  rw [heval] at hn
  rw [LFunction_eq_abelLFunction χ hχ (hσ.trans_le hs), abelLFunction,
    mellin_characterPrefix_eq_integral, norm_mul]
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / σ) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

/-- On the strip used in Gaussian extraction, only linear vertical growth is needed. -/
theorem norm_LFunction_le_linear_on_strip (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs₀ : (1 / 4 : ℝ) ≤ s.re) (hs₁ : s.re ≤ 7 / 4) :
    ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * (1 + |s.im|) := by
  have hb := norm_LFunction_le_modulus_mul_norm_div χ hχ
    (by norm_num : (0 : ℝ) < 1 / 4) hs₀
  have hn : ‖s‖ ≤ 7 / 4 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at h
    linarith
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hi : 0 ≤ |s.im| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hn hq]

/-- Fixed-strip exponential growth, with explicit constants and no primitivity restriction. -/
theorem exists_vertical_exponential_growth (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
      (1 / 4 : ℝ) ≤ s.re → s.re ≤ 7 / 4 →
      ‖χ.LFunction s‖ ≤ A * Real.exp (B * |s.im|) := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  refine ⟨7 * (q : ℝ), by positivity, 1, by norm_num, ?_⟩
  intro s hs₀ hs₁
  calc
    ‖χ.LFunction s‖ ≤ 7 * (q : ℝ) * (1 + |s.im|) :=
      norm_LFunction_le_linear_on_strip χ hχ hs₀ hs₁
    _ ≤ 7 * (q : ℝ) * Real.exp |s.im| :=
      mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp |s.im|)
        (by positivity)
    _ = _ := by rw [one_mul]

end DirichletWeylBound
