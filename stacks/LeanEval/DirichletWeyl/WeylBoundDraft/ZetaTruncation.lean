module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaTruncation

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

noncomputable def cutoffFract (N : ℝ) (x : ℝ) : ℂ :=
  if N < x then ((Int.fract x : ℝ) : ℂ) else 0

noncomputable def remainder (N : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi N, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

theorem norm_cutoffFract_le (N x : ℝ) : ‖cutoffFract N x‖ ≤ 1 := by
  unfold cutoffFract
  split_ifs
  · simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)] using
      (Int.fract_lt_one x).le
  · simp

theorem measurable_cutoffFract (N : ℝ) : Measurable (cutoffFract N) := by
  exact Measurable.ite measurableSet_Ioi (Complex.continuous_ofReal.measurable.comp measurable_fract)
    measurable_const

theorem locallyIntegrable_cutoffFract (N : ℝ) : LocallyIntegrable (cutoffFract N) := by
  apply (locallyIntegrable_const (1 : ℝ)).mono (measurable_cutoffFract N).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa using norm_cutoffFract_le N x

theorem cutoffFract_isBigO_top (N : ℝ) :
    cutoffFract N =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => ?_⟩
  simpa using norm_cutoffFract_le N x

theorem cutoffFract_isBigO_zero {N : ℝ} (hN : 0 < N) (b : ℝ) :
    cutoffFract N =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0, x < N :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN)
  filter_upwards [ht] with x hx
  simp [cutoffFract, not_lt.mpr hx.le]

theorem mellin_cutoffFract {N : ℝ} (hN : 0 < N) (s : ℂ) :
    mellin (cutoffFract N) (-s) = remainder N s := by
  unfold mellin remainder
  have heq : (∫ x : ℝ in Set.Ioi 0, (x : ℂ) ^ (-s - 1) • cutoffFract N x) =
      ∫ x : ℝ in Set.Ioi N, (x : ℂ) ^ (-s - 1) • cutoffFract N x := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Set.Ioi_subset_Ioi hN.le)
    exact Eventually.of_forall fun x hx => by simp [cutoffFract, show ¬N < x from hx.2]
  rw [heq]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change N < x at hx
  dsimp only
  simp only [cutoffFract, ite_eq_left hx, smul_eq_mul]
  rw [show -s - 1 = -(s + 1) by ring, mul_comm]

theorem differentiableAt_remainder {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (remainder N) s := by
  have hm := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := 0)
    (b := -s.re - 1) ((locallyIntegrable_cutoffFract N).locallyIntegrableOn (Set.Ioi 0))
    (cutoffFract_isBigO_top N) (by simpa using hs)
    (cutoffFract_isBigO_zero hN (-s.re - 1)) (by simp only [neg_re]; linarith)
  have he : remainder N = fun s => mellin (cutoffFract N) (-s) :=
    funext fun z => (mellin_cutoffFract hN z).symm
  rw [he]
  exact hm.comp s differentiableAt_id.neg

theorem integrable_remainder {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi N) := by
  have hi := mellinConvergent_of_isBigO_rpow (s := -s) (a := 0) (b := -s.re - 1)
    ((locallyIntegrable_cutoffFract N).locallyIntegrableOn (Set.Ioi 0))
    (cutoffFract_isBigO_top N) (by simpa using hs)
    (cutoffFract_isBigO_zero hN (-s.re - 1)) (by simp only [neg_re]; linarith)
  have hi' := hi.mono_set (Set.Ioi_subset_Ioi hN.le)
  apply hi'.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change N < x at hx
  simp only [cutoffFract, ite_eq_left hx, smul_eq_mul]
  rw [show -s - 1 = -(s + 1) by ring, mul_comm]

theorem norm_remainder_le {N : ℝ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ‖remainder N s‖ ≤ N ^ (-s.re) / s.re := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN
  have hp : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioi N),
      ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ x ^ (-s.re - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN.trans hx)]
    have hf : ‖((Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)] using
        (Int.fract_lt_one x).le
    convert mul_le_of_le_one_left (Real.rpow_nonneg (hN.trans hx).le _) hf using 1
    congr 1
    simp
    ring
  have he : (∫ x : ℝ in Set.Ioi N, x ^ (-s.re - 1)) = N ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN,
      show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
  exact (norm_integral_le_of_norm_le hi hp).trans_eq he

noncomputable def tailCoeff (N n : ℕ) : ℂ := if N < n then 1 else 0
noncomputable def partialSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s

theorem tailCoeff_prefix (N m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, tailCoeff N k) = (m - N : ℕ) := by
  unfold tailCoeff
  rw [← Finset.sum_filter]
  have hf : {k ∈ Finset.Icc 1 m | N < k} = Finset.Ioc N m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hf]
  simp

theorem tailCoeff_norm_le (N n : ℕ) : ‖tailCoeff N n‖ ≤ 1 := by
  unfold tailCoeff
  split_ifs <;> simp

theorem zeta_eq_partialSum_add_tail (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = partialSum N s + LSeries (tailCoeff N) s := by
  let head : ℕ → ℂ := fun n => if n ≤ N then 1 else 0
  have hh : LSeriesSummable head s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
      (fun n _ => by dsimp [head]; split_ifs <;> simp) hs
  have ht : LSeriesSummable (tailCoeff N) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => tailCoeff_norm_le N n) hs
  have he : head + tailCoeff N = 1 := by
    funext n
    dsimp [head, tailCoeff]
    split_ifs <;> simp_all
    omega
  have hhead : LSeries head s = partialSum N s := by
    unfold LSeries partialSum
    rw [tsum_eq_sum (s := Finset.Icc 1 N) ?_]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hn).1; omega)]
      simp only [head, ite_eq_left (Finset.mem_Icc.mp hn).2]
    · intro n hn
      by_cases hzero : n = 0
      · simp [hzero]
      · have hnN : ¬n ≤ N := by simp only [Finset.mem_Icc] at hn; omega
        simp [LSeries.term_of_ne_zero hzero, head, hnN]
  calc
    riemannZeta s = LSeries (1 : ℕ → ℂ) s := (LSeriesHasSum_one hs).LSeries_eq.symm
    _ = LSeries head s + LSeries (tailCoeff N) s := by rw [← he, LSeries_add hh ht]
    _ = _ := by rw [hhead]

theorem tail_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (tailCoeff N) s = s * ∫ x : ℝ in Set.Ioi (N : ℝ),
      ((x : ℂ) - N - (Int.fract x : ℝ)) * (x : ℂ) ^ (-(s + 1)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [LSeries_eq_mul_integral' (tailCoeff N) (r := 1) zero_le_one hs ?_]
  · congr 1
    have he : (∫ x : ℝ in Set.Ioi 1,
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, tailCoeff N k) * (x : ℂ) ^ (-(s + 1))) =
        ∫ x : ℝ in Set.Ioi (N : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, tailCoeff N k) * (x : ℂ) ^ (-(s + 1)) := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (Set.Ioi_subset_Ioi hN')
      apply Eventually.of_forall
      intro x hx
      have hxN : x ≤ (N : ℝ) := not_lt.mp hx.2
      have hf : ⌊x⌋₊ ≤ N := by simpa using Nat.floor_mono hxN
      simp [tailCoeff_prefix, Nat.sub_eq_zero_of_le hf]
    rw [he]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hfloor : N ≤ ⌊x⌋₊ := by
      simpa only [Nat.floor_natCast] using Nat.floor_mono (show (N : ℝ) ≤ x from hx.le)
    have hx0 : 0 ≤ x := (zero_lt_one.trans_le hN').le.trans hx.le
    have hf : (⌊x⌋₊ : ℝ) = x - Int.fract x := by
      rw [natCast_floor_eq_intCast_floor hx0, Int.fract]
      ring
    dsimp only
    rw [tailCoeff_prefix, Nat.cast_sub hfloor]
    congr 1
    rw [show (⌊x⌋₊ : ℂ) = ((⌊x⌋₊ : ℝ) : ℂ) by simp, hf]
    push_cast
    ring
  · refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun n => ?_⟩
    have hn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ‖tailCoeff N k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    simp only [Real.rpow_one, Real.norm_natCast, one_mul]
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => tailCoeff_norm_le N k
      _ = n := by simp

theorem cpow_mul_sub (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  nth_rw 1 [← Complex.cpow_one (x : ℂ)]
  rw [← Complex.cpow_add _ _ hx0]
  congr 1
  ring

theorem cpow_mul_neg (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (-s) = (x : ℂ) ^ (1 - s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  nth_rw 1 [← Complex.cpow_one (x : ℂ)]
  rw [← Complex.cpow_add _ _ hx0]
  congr 1

theorem zeta_truncation_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = partialSum N s + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * remainder N s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; simp [this] at hs
  have hi1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [neg_re]; linarith) hN0
  have hi2 : IntegrableOn (fun x : ℝ => (N : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith) hN0).const_mul _
  have hi12 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) -
      (N : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := hi1.sub hi2
  have hr := integrable_remainder hN0 (zero_lt_one.trans hs)
  have he : (∫ x : ℝ in Set.Ioi (N : ℝ),
      ((x : ℂ) - N - (Int.fract x : ℝ)) * (x : ℂ) ^ (-(s + 1))) =
      (∫ x : ℝ in Set.Ioi (N : ℝ), (x : ℂ) ^ (-s)) -
      (N : ℂ) * (∫ x : ℝ in Set.Ioi (N : ℝ), (x : ℂ) ^ (-(s + 1))) - remainder N s := by
    unfold remainder
    rw [← integral_const_mul, ← integral_sub hi1 hi2, ← integral_sub hi12 hr]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [← cpow_mul_sub x (hN0.trans hx) s]
    ring
  rw [zeta_eq_partialSum_add_tail N hs, tail_integral hN hs, he,
    integral_Ioi_cpow_of_lt (by simp only [neg_re]; linarith : (-s).re < -1) hN0,
    integral_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) hN0,
    show -s + 1 = -(s - 1) by ring, show -(s + 1) + 1 = -s by ring,
    neg_div_neg_eq, neg_div_neg_eq]
  have hp : (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
    simpa using cpow_mul_neg N hN0 s
  rw [show -(s - 1) = 1 - s by ring]
  simp only [Complex.ofReal_natCast]
  rw [← mul_div_assoc, hp]
  field_simp
  ring

theorem differentiable_partialSum (N : ℕ) : Differentiable ℂ (partialSum N) := by
  intro s
  unfold partialSum
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact (differentiableAt_const (1 : ℂ)).div (differentiableAt_id.const_cpow (Or.inl hn0))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))

noncomputable def regularizedApprox (N : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (partialSum N s - s * remainder N s) + (N : ℂ) ^ (1 - s)

theorem differentiableAt_regularizedApprox {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularizedApprox N) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ((differentiableAt_id.sub_const 1).mul ((differentiable_partialSum N s).sub
    (differentiableAt_id.mul (differentiableAt_remainder hN0 hs)))).add
    (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hNc))

theorem regularized_zeta_eq {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = regularizedApprox N s := by
  let S : Set ℂ := {s | 0 < s.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hpc : IsPreconnected S := (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have htwo : (2 : ℂ) ∈ S := by norm_num [S]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := regularizedApprox N) ?_ ?_ hpc htwo ?_ hs
  · exact DifferentiableOn.analyticOnNhd differentiable_riemannZeta₁.differentiableOn hS
  · exact DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_regularizedApprox hN hz).differentiableWithinAt) hS
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) => ?_)
    · exact (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (by norm_num : 1 < (2 : ℂ).re)
    · have hz1 : z ≠ 1 := by intro h; norm_num [h] at hz
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hmul : riemannZeta₁ z = (z - 1) * riemannZeta z := by
        rw [riemannZeta_eq_inv_sub_mul hz1]
        field_simp
      rw [hmul, zeta_truncation_of_one_lt_re hN hz]
      unfold regularizedApprox
      field_simp
      ring

/-- Exact Euler truncation, with the finite sum including its right endpoint. -/
theorem zeta_truncation {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = partialSum N s + (N : ℂ) ^ (1 - s) / (s - 1) -
      s * remainder N s := by
  have hzsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, regularized_zeta_eq hN hs]
  unfold regularizedApprox
  field_simp
  ring

/-- Quantitative remainder estimate for the genuine analytically continued zeta function. -/
theorem norm_zeta_sub_partialSum_sub_pole_le {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - partialSum N s - (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      ‖s‖ * (N : ℝ) ^ (-s.re) / s.re := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [zeta_truncation hN hs hs1]
  have he : partialSum N s + (N : ℂ) ^ (1 - s) / (s - 1) - s * remainder N s -
      partialSum N s - (N : ℂ) ^ (1 - s) / (s - 1) = -(s * remainder N s) := by ring
  rw [he, norm_neg, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_remainder_le hN0 hs) (norm_nonneg s)).trans_eq
    (by ring)

end DirichletWeylBound.ZetaTruncation
