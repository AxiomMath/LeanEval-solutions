module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PeriodicAbel

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

variable {q : ℕ} [NeZero q]

noncomputable def bound (A : ZMod q → ℂ) : ℝ := ∑ j : ZMod q, ‖A j‖

lemma bound_nonneg (A : ZMod q → ℂ) : 0≤bound A := Finset.sum_nonneg (fun _ _=>norm_nonneg _)

lemma norm_le_bound (A : ZMod q → ℂ) (j : ZMod q) : ‖A j‖≤bound A :=
  Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ j)

noncomputable def summatory (A : ZMod q → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, A k

/-- A zero-mean periodic coefficient sums to zero over every full period. -/
theorem sum_period (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0) (n : ℕ) :
    (∑ k ∈ Finset.range q, A ((n + k : ℕ) : ZMod q)) = 0 := by
  have he : ∑ k : ZMod q, A ((n : ZMod q) + k) = 0 := by
    calc
      (∑ k : ZMod q, A ((n : ZMod q) + k)) = ∑ k : ZMod q, A k :=
        Fintype.sum_equiv (Equiv.addLeft (n : ZMod q)) _ _ (fun _ => rfl)
      _ = 0 := hA
  rw [← Fin.sum_univ_eq_sum_range]
  have hcast (i : Fin q) : ZMod.finEquiv q i = (i : ℕ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact (Fin.cast_val_eq_self i).symm
  have hh := ((ZMod.finEquiv q).toEquiv.sum_comp (fun k => A ((n : ZMod q) + k))).trans he
  change (∑ i : Fin q, A ((n : ZMod q) + ZMod.finEquiv q i)) = 0 at hh
  simpa only [hcast, Nat.cast_add] using hh

/-- Partial sums of zero-mean periodic coefficients have a genuine finite bound. -/
theorem norm_summatory_le (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0)
    (x : ℝ) : ‖summatory A x‖ ≤ ((q : ℝ)*bound A) := by
  let P : ℕ → ℂ := fun n => ∑ k ∈ Finset.range n, A ((k + 1 : ℕ) : ZMod q)
  have hper : Function.Periodic P q := by
    intro n
    dsimp [P]
    rw [Finset.sum_range_add]
    have hz : (∑ k ∈ Finset.range q, A ((n + k + 1 : ℕ) : ZMod q)) = 0 := by
      simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm 1] using
        sum_period A hA (n + 1)
    rw [hz, add_zero]
  have hsummatory : summatory A x = P ⌊x⌋₊ := by
    unfold summatory P
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    change (∑ k ∈ Finset.range (⌊x⌋₊ + 1 - 1), A ((1 + k : ℕ) : ZMod q)) = _
    simp only [Nat.add_sub_cancel, add_comm 1]
  rw [hsummatory, ← hper.map_mod_nat]
  calc
    ‖P (⌊x⌋₊ % q)‖ ≤ ∑ k ∈ Finset.range (⌊x⌋₊ % q), ‖A ((k + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊x⌋₊ % q), bound A :=
      Finset.sum_le_sum fun k _ => norm_le_bound A _
    _ = (⌊x⌋₊ % q : ℕ)*bound A := by simp
    _ ≤ ((q : ℝ)*bound A) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.mod_lt ⌊x⌋₊ (NeZero.pos q)).le) (bound_nonneg A)

omit [NeZero q] in
/-- Floor-indexed coefficient sums are locally integrable. -/
theorem locallyIntegrableOn_summatory (A : ZMod q → ℂ) :
    LocallyIntegrableOn (summatory A) (Set.Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc (fun k : ℕ => A k) (m := 1) (a := 0)
    le_rfl ((locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn (Set.Ici 0))
  have h' : LocallyIntegrableOn (summatory A) (Set.Ici 0) := by
    change LocallyIntegrableOn (fun t : ℝ => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, A k) (Set.Ici 0)
    simpa only [one_mul] using h
  exact h'.mono_set Set.Ioi_subset_Ici_self

omit [NeZero q] in
theorem summatory_eq_zero_of_lt_one (A : ZMod q → ℂ) {x : ℝ}
    (hx : x < 1) : summatory A x = 0 := by
  simp [summatory, Nat.floor_eq_zero.mpr hx]

theorem summatory_isBigO_top (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0) :
    summatory A =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨((q : ℝ)*bound A), Filter.Eventually.of_forall fun x => ?_⟩
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using
    norm_summatory_le A hA x

omit [NeZero q] in
theorem summatory_isBigO_zero (A : ZMod q → ℂ) (b : ℝ) :
    summatory A =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht] with x hx
  simp only [summatory_eq_zero_of_lt_one A hx, norm_zero, zero_mul, le_refl]

noncomputable def abelLFunction (A : ZMod q → ℂ) (s : ℂ) : ℂ :=
  s * mellin (summatory A) (-s)

theorem differentiableAt_abelLFunction (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (abelLFunction A) s := by
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := 0)
    (b := -s.re - 1) (locallyIntegrableOn_summatory A)
    (summatory_isBigO_top A hA) (by simpa using hs)
    (summatory_isBigO_zero A (-s.re - 1)) (by simp only [neg_re]; linarith)
  exact differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)

omit [NeZero q] in
theorem mellin_summatory_eq_integral (A : ZMod q → ℂ) (s : ℂ) :
    mellin (summatory A) (-s) =
      ∫ t : ℝ in Set.Ioi 1, summatory A t * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have heq : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (-s - 1) • summatory A t) =
      ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s - 1) • summatory A t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
    intro hmem
    have ht1 : t < 1 := lt_of_le_of_ne (not_lt.mp hmem.2) ht
    simp only [summatory_eq_zero_of_lt_one A ht1, smul_zero]
  rw [heq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]

theorem LFunction_eq_abelLFunction (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0)
    {s : ℂ} (hs : 0 < s.re) : ZMod.LFunction A s = abelLFunction A s := by
  let S : Set ℂ := {s | 0 < s.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected S := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have htwo : (2 : ℂ) ∈ S := by norm_num [S]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := abelLFunction A) ?_ ?_ hpc htwo ?_ hs
  · exact DifferentiableOn.analyticOnNhd
      (fun z _ => (ZMod.differentiable_LFunction_of_sum_zero hA z).differentiableWithinAt) hS
  · exact DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_abelLFunction A hA hz).differentiableWithinAt) hS
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) => ?_)
    · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (by norm_num : 1 < (2 : ℂ).re)
    · rw [ZMod.LFunction_eq_LSeries A hz, abelLFunction,
        mellin_summatory_eq_integral]
      apply LSeries_eq_mul_integral (fun n : ℕ => A n) (r := 0) le_rfl (by linarith)
        (ZMod.LSeriesSummable_of_one_lt_re A hz)
      refine isBigO_iff.mpr ⟨((q : ℝ)*bound A), Filter.Eventually.of_forall fun n => ?_⟩
      have hn := norm_summatory_le A hA (n : ℝ)
      simpa only [summatory, Nat.floor_natCast, Real.rpow_zero, norm_one, mul_one] using hn

/-- The Abel integral is genuinely absolutely integrable on the positive half-plane. -/
theorem integrable_abel_integrand (A : ZMod q → ℂ) (hA : ∑ j : ZMod q, A j=0)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => summatory A t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hm := mellinConvergent_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    (locallyIntegrableOn_summatory A) (summatory_isBigO_top A hA)
    (by simpa using hs) (summatory_isBigO_zero A (-s.re - 1))
    (by simp only [neg_re]; linarith)
  have hm' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • summatory A t)
      (Set.Ioi 1) := hm.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  convert hm' using 1
  ext t
  rw [smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]

/-- A conductor-dependent polynomial bound throughout every positive right half-plane. -/
theorem norm_LFunction_le_modulus_mul_norm_div (A : ZMod q → ℂ)
    (hA : ∑ j : ZMod q, A j=0) {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖ZMod.LFunction A s‖ ≤ ((q : ℝ)*bound A) * ‖s‖ / σ := by
  have hi : IntegrableOn (fun t : ℝ => ((q : ℝ)*bound A) * t ^ (-σ - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) zero_lt_one).const_mul _
  have hp : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 1),
      ‖summatory A t * (t : ℂ) ^ (-(s + 1))‖ ≤ ((q : ℝ)*bound A) * t ^ (-σ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    apply mul_le_mul (norm_summatory_le A hA t)
      (Real.rpow_le_rpow_of_exponent_le ht.le ?_)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (mul_nonneg (Nat.cast_nonneg q) (bound_nonneg A))
    simp only [neg_re, add_re, one_re]
    linarith
  have heval : (∫ t : ℝ in Set.Ioi 1, ((q : ℝ)*bound A) * t ^ (-σ - 1)) = ((q : ℝ)*bound A) / σ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -σ - 1 < -1) zero_lt_one,
      show -σ - 1 + 1 = -σ by ring]
    simp only [Real.one_rpow, neg_div_neg_eq, one_div]
    ring
  have hn := norm_integral_le_of_norm_le hi hp
  rw [heval] at hn
  rw [LFunction_eq_abelLFunction A hA (hσ.trans_le hs), abelLFunction,
    mellin_summatory_eq_integral, norm_mul]
  calc
    _ ≤ ‖s‖ * (((q : ℝ)*bound A) / σ) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

end DirichletWeylBound.PeriodicAbel
