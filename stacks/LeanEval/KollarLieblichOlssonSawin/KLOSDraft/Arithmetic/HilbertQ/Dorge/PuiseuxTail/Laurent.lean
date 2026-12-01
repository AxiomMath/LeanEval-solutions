/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/PuiseuxTail.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/
module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.Growth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.LaurentInfra

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Puiseux tail: Laurent coefficients and tail terms

Norm bounds for real complex powers on tail spheres (`laurent_tail_term_bound`), reality of
Laurent coefficients (`laurent_coeff_real`), the Laurent expansion of `H`
(`laurent_H_expansion_of_G`) and the polynomial-tail lemmas.
-/

open Filter Topology

namespace DorgeBauer

/-
**Norm bound for a real complex power on a tail sphere.**

For `z` on `sphere x (x/2)` with `2 ≤ x`, and any real exponent `σ ≤ s'`, the complex power
`z ^ σ` is bounded by `2^|s'| · x^{s'}`.  (On the sphere `‖z‖ = θ·x` with `θ ∈ [1/2, 2]`.)
-/
lemma laurent_tail_term_bound (z : ℂ) (x σ s' : ℝ) (hx : 2 ≤ x)
    (hz : z ∈ Metric.sphere (x : ℂ) (x / 2)) (hσ : σ ≤ s') :
    ‖z ^ ((σ : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ |s'| * x ^ s' := by
  have h_norm_bound : ‖z‖ ^ σ ≤ ‖z‖ ^ s' := by
    refine Real.rpow_le_rpow_of_exponent_le ?_ hσ
    have := norm_sub_le (z : ℂ) (z - x)
    norm_num at *
    linarith [abs_of_nonneg (by positivity : 0 ≤ x)]
  -- Write `‖z‖` as `θ * x` with `θ = ‖z‖ / x ∈ [1/2, 2]`.
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ‖z‖ = θ * x ∧ 1 / 2 ≤ θ ∧ θ ≤ 2 := by
    refine ⟨‖z‖ / x, ?_, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
    · have := norm_sub_le (z : ℂ) (z - x)
      norm_num at *
      rw [le_div_iff₀] <;> linarith [abs_of_nonneg (by positivity : 0 ≤ x)]
    · rw [div_le_iff₀ (by positivity)]
      have := norm_add_le (z - x) x
      simp_all [Complex.normSq, Complex.norm_def]
      grind
  -- Now bound `θ ^ s'`. Since `1/2 ≤ θ ≤ 2`, we have `θ ^ s' ≤ 2 ^ |s'|`.
  have h_theta_bound : θ ^ s' ≤ 2 ^ |s'| := by
    by_cases hs' : 0 ≤ s'
    · rw [abs_of_nonneg hs']
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    · rw [abs_of_neg (not_le.mp hs'), Real.rpow_neg (by linarith)]
      rw [← Real.inv_rpow (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  calc ‖z ^ ((σ : ℝ) : ℂ)‖ = ‖z‖ ^ σ := Complex.norm_cpow_real _ _
    _ ≤ ‖z‖ ^ s' := h_norm_bound
    _ = (θ * x) ^ s' := by rw [hθ.1]
    _ = θ ^ s' * x ^ s' := Real.mul_rpow (by linarith [hθ.2.1]) (by linarith)
    _ ≤ (2 : ℝ) ^ |s'| * x ^ s' :=
      mul_le_mul_of_nonneg_right h_theta_bound (Real.rpow_nonneg (by linarith) _)

/-
**Reality of the Laurent/Taylor coefficients.**

The Taylor coefficients of the removable-singularity extension `G` at `0` are real, because
`G` takes real values on the positive real segment (it equals a real branch value there).
-/
lemma laurent_coeff_real
    (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (g : ℝ → ℝ) (T₁ Tr : ℝ)
    (hTrb : 2 ≤ Tr) (hTrT1 : T₁ ≤ Tr)
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) (m : ℕ) :
    (iteratedDeriv m G 0).im = 0 := by
  have hr : (0:ℝ) < min ρ ((3 * Tr / 2) ^ (-(1 : ℝ) / e)) := lt_min hρ (by positivity)
  refine DorgeBauer.iteratedDeriv_im_zero_of_real_on_pos G
      (min ρ ((3 * Tr / 2) ^ (-(1 : ℝ) / e))) hr
      (hG.mono (Metric.ball_subset_ball (min_le_left _ _))) ?_ m
  intro t ht ht'
  have := hrel ((2 / 3) * t ^ (- (e : ℝ))) ?_
      ((3 * ((2 / 3) * t ^ (- (e : ℝ))) / 2 : ℝ) : ℂ) ?_ <;> norm_num at *
  · rw [hFG] at this
    · convert congr_arg Complex.im
        (show G t = (g (3 * (2 / 3 * (t ^ e) ⁻¹) / 2) : ℂ) * t ^ Kf from ?_) using 1
      · norm_cast
      · convert congr_arg (fun x : ℂ ↦ x * t ^ Kf) this.symm using 1
        · rw [show (2 / (3 * (2 / 3 * (t ^ e : ℂ) ⁻¹))) = (t ^ e : ℂ) by
            ring_nf
            norm_num [ht.ne']]
          norm_cast
          norm_num [ht.ne', ht.le]
          rw [← Complex.cpow_natCast, ← Complex.cpow_mul, mul_inv_cancel₀ (by
            norm_cast
            linarith), Complex.cpow_one]
          · norm_num [ht.ne']
          · norm_num [Complex.log_im]
            rw [Complex.arg_ofReal_of_nonneg ht.le]
            norm_num
            linarith [Real.pi_pos]
          · norm_num [Complex.log_im]
            rw [Complex.arg_ofReal_of_nonneg ht.le]
            norm_num
            linarith [Real.pi_pos]
        · convert congr_arg (fun x : ℂ ↦ x * t ^ Kf)
            (hagree (3 * (2 / 3 * (t ^ e) ⁻¹) / 2) ?_ |> Eq.symm) using 1
          · norm_num [Complex.ofReal_cpow, ht.le]
          · have h_exp : t ^ e < (3 * Tr / 2) ^ (-1 : ℝ) :=
              lt_of_lt_of_le (pow_lt_pow_left₀ ht'.2 (by positivity) (by positivity))
                (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                    div_mul_cancel₀ _ (by positivity)])
            rw [Real.rpow_neg_one] at h_exp
            nlinarith [inv_mul_cancel₀ (show (3 * Tr / 2) ≠ 0 by positivity),
              inv_mul_cancel₀ (show (t ^ e) ≠ 0 by positivity), pow_pos ht e]
    · norm_num [ht.ne']
    · refine lt_of_eq_of_lt ?_ ht'.1
      ring_nf
      norm_num [ht.ne']
      rw [abs_of_pos ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (by positivity), Real.rpow_one]
  · have h_exp : t ^ e < (3 * Tr / 2) ^ (-1 : ℝ) :=
      lt_of_lt_of_le (pow_lt_pow_left₀ ht'.2 (by positivity) (by positivity))
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ _ (by positivity)])
    norm_num [Real.rpow_neg_one] at *
    rw [lt_div_iff₀] at h_exp <;> nlinarith [pow_pos ht e, mul_inv_cancel₀ (ne_of_gt (pow_pos ht e))]
  · ring_nf
    norm_num [ht.le]
    rw [abs_of_pos ht]

/-
**On-sphere Puiseux expansion of `H` of a given order.** -/
lemma laurent_H_expansion_of_G
    (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (Tr : ℝ) (hTrb : 2 ≤ Tr)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) (n : ℕ) :
    ∃ (R : ℂ → ℂ) (T M : ℝ), Tr ≤ T ∧ 2 ≤ T ∧ 0 ≤ M ∧
      ∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = (∑ m ∈ Finset.range n,
              (iteratedDeriv m G 0 / (m.factorial : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ))
            + z ^ ((((Kf : ℝ) - n) / e : ℝ) : ℂ) * R (z⁻¹ ^ ((e : ℂ)⁻¹))
          ∧ ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M := by
  obtain ⟨R, δ, M', hδ, hM', htay, hRb⟩ := analytic_taylor_remainder_bound G (hG 0 (Metric.mem_ball_self hρ)) n

  obtain ⟨T, hT⟩ : ∃ T : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ z : ℂ,
      z ∈ Metric.sphere (x : ℂ) (x / 2) → ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < min δ ρ := by

    obtain ⟨T', hT'⟩ : ∃ T : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ ∀ x : ℝ, T ≤ x → ∀ z : ℂ,
        z ∈ Metric.sphere (x : ℂ) (x / 2) → ‖z⁻¹‖ < (min δ ρ) ^ e := by
      refine ⟨Tr + 2 + (min δ ρ ^ e) ⁻¹ * 2, ?_, ?_, ?_⟩
      · linarith [inv_nonneg.2 (pow_nonneg (le_min hδ.le hρ.le) e)]
      · exact le_add_of_le_of_nonneg (by linarith) (by positivity)
      · intro x hx z hz
        have hz_norm : ‖z‖ ≥ x / 2 := by
          have := norm_sub_le (z : ℂ) (z - x)
          norm_num at *
          linarith [abs_le.mp this]
        norm_num at *
        rw [inv_eq_one_div, div_lt_iff₀] <;>
          nlinarith [show 0 < min δ ρ ^ e by positivity,
            inv_mul_cancel₀ (show (min δ ρ ^ e) ≠ 0 by positivity)]
    refine ⟨T', hT'.1, hT'.2.1, fun x hx z hz ↦ ?_⟩
    convert Real.rpow_lt_rpow (by positivity) (hT'.2.2 x hx z hz)
      (inv_pos.mpr (by positivity : 0 < (e : ℝ))) using 1
    · rw [← Complex.norm_cpow_real]
      norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (by positivity), Real.rpow_one]
  refine ⟨R, T, M', hT.1, hT.2.1, hM', ?_⟩
  intro x hx z hz
  have hz_pos : 0 < z.re := by
    have hz_re : Complex.re z ≥ x - x / 2 := by
      have hznorm : ‖z - x‖ = x / 2 := mem_sphere_iff_norm.mp hz
      have hzre_abs : |Complex.re z - x| ≤ x / 2 :=
        hznorm ▸ Complex.abs_re_le_norm (z - x) |> le_trans (by norm_num)
      linarith [abs_le.mp hzre_abs]
    linarith
  have hw_pos : 0 < ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ := by
    by_cases hz_zero : z = 0 <;> simp_all [Complex.cpow_def]
  have hw_δ : ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < δ :=
    lt_of_lt_of_le (hT.2.2 x hx z hz) (min_le_left _ _)
  have hw_ρ : ‖z⁻¹ ^ ((e : ℂ)⁻¹)‖ < ρ :=
    lt_of_lt_of_le (hT.2.2 x hx z hz) (min_le_right _ _)
  have hH_val : H z = G (z⁻¹ ^ ((e : ℂ)⁻¹)) / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf := by
    rw [hrel x (by linarith) z hz, hFG _ hw_pos hw_ρ]
  have hG_val : G (z⁻¹ ^ ((e : ℂ)⁻¹)) =
      ∑ m ∈ Finset.range n, (iteratedDeriv m G 0 / (m.factorial : ℂ)) * (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ m +
        (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ n * R (z⁻¹ ^ ((e : ℂ)⁻¹)) :=
    htay _ hw_δ
  have hR_bound : ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M' := hRb _ hw_δ
  refine ⟨?_, hR_bound⟩
  convert laurent_sphere_identity e Kf n he
    (fun m ↦ iteratedDeriv m G 0 / (m.factorial : ℂ)) (R (z⁻¹ ^ (e : ℂ) ⁻¹))
    (G (z⁻¹ ^ (e : ℂ) ⁻¹)) z hz_pos (by rw [hG_val]) using 1

/-
**A function analytic on `Ioi T₀` equal to a polynomial on a tail is that polynomial.**

If `g` is `C^∞` on `Ici T₀`, real-analytic on `Ioi T₀`, and equals `q.eval` on `[T, ∞)` for
some `T > T₀`, then `g = q.eval` on all of `Ici T₀`.
-/
lemma eq_poly_of_tail_of_analytic (T₀ : ℤ) (g : ℝ → ℝ) (q : Polynomial ℝ) (T : ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hT : (T₀ : ℝ) < T)
    (htail : ∀ y : ℝ, T ≤ y → g y = q.eval y) :
    ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x := by
  -- Identity theorem: two analytic functions agreeing on a set with an accumulation point are
  -- equal everywhere. Here `g` and `q.eval` agree on `[T, ∞)`, which has `T` as an accumulation point.
  have h_eq_on_Ioi : ∀ x : ℝ, x > T₀ → g x = q.eval x := by
    have h_poly_ana : AnalyticOnNhd ℝ (fun x ↦ q.eval x) (Set.Ioi (T₀ : ℝ)) := by
      apply ContDiff.analyticOnNhd
      simp only [Polynomial.eval_eq_sum_range]
      fun_prop
    apply hgana.eqOn_of_preconnected_of_eventuallyEq h_poly_ana (z₀ := (T + 1 : ℝ))
    · exact isPreconnected_Ioi
    · exact Set.mem_Ioi.mpr (show (T₀ : ℝ) < T + 1 by linarith)
    · filter_upwards [lt_mem_nhds (show T + 1 > T by linarith)] with x hx using htail x hx.le
  intro x hx
  cases lt_or_eq_of_le hx <;> simp_all
  -- By right-continuity of `g` at `x`, the limit of `g y` as `y → x⁺` is `g x`.
  have h_cont_right : Filter.Tendsto g (nhdsWithin x (Set.Ioi x)) (nhds (g x)) := by
    have := hg.continuousOn x (by norm_num)
    exact this.mono_left (nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h_cont_right (Filter.Tendsto.congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ by rw [h_eq_on_Ioi y hy])
    (q.continuous.continuousWithinAt))

/-
**A non-natural Puiseux exponent exists (from non-polynomiality).**

If `g` is not (eventually) a polynomial, then some Taylor coefficient of `G` with a
non-natural exponent `(Kf-m)/e` is nonzero.  Otherwise all exponents would be natural and
`H` (hence `g`) would be a polynomial, contradicting `hnp`.
-/
lemma laurent_nonnat_exp
    (T₀ : ℤ) (g : ℝ → ℝ) (ρ : ℝ) (Kf : ℕ) (F G : ℂ → ℂ) (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hFG : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf)
    (_hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (e : ℕ) (he : 1 ≤ e) (H : ℂ → ℂ) (T₁ Tr : ℝ)
    (hTrb : 2 ≤ Tr) (hTrT1 : T₁ ≤ Tr) (_hT1T0 : (T₀ : ℝ) < T₁)
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) :
    ∃ m : ℕ, iteratedDeriv m G 0 ≠ 0 ∧ ∀ i : ℕ, (((Kf : ℝ) - m) / e) ≠ (i : ℝ) := by
  contrapose! hnp
  simp_all [Polynomial.eval_eq_sum_range]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y →
      g y = ∑ m ∈ Finset.range (Kf + 1),
        (iteratedDeriv m G 0 / (m.factorial : ℂ)).re * y ^ ((Kf - m) / e : ℕ) := by
    -- Choose a threshold `T` such that `y⁻¹ ^ (1/e) < ρ` for all `y ≥ T`.
    obtain ⟨T', hT'⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y →
        (y : ℂ)⁻¹ ^ ((e : ℂ)⁻¹) ∈ Metric.ball 0 ρ ∧ 0 < ‖(y : ℂ)⁻¹ ^ ((e : ℂ)⁻¹)‖ := by
      -- Choose `T` such that `y⁻¹ ^ (1/e) < ρ` for all `y ≥ T`.
      obtain ⟨T₂, hT₂⟩ : ∃ T : ℝ, T₀ < T ∧ ∀ y : ℝ, T ≤ y → (y : ℝ)⁻¹ ^ (1 / e : ℝ) < ρ := by
        have h_lim : Filter.Tendsto (fun y : ℝ ↦ y⁻¹ ^ (1 / e : ℝ)) Filter.atTop (nhds 0) :=
          le_trans (Filter.Tendsto.rpow (tendsto_inv_atTop_zero) tendsto_const_nhds <|
            Or.inr <| by positivity) <| by norm_num [show e ≠ 0 by positivity]
        exact Filter.eventually_atTop.mp (h_lim.eventually (gt_mem_nhds hρ)) |>
          fun ⟨T, hT⟩ ↦ ⟨Max.max (T₀ + 1) T, by norm_num,
            fun y hy ↦ hT y <| le_trans (le_max_right _ _) hy⟩
      refine ⟨Max.max T₂ 1, ?_, ?_⟩ <;> norm_num [hT₂]
      exact fun y hy₁ hy₂ ↦ ⟨by simpa [abs_of_nonneg (by linarith : 0 ≤ y)] using hT₂.2 y hy₁, by positivity⟩
    refine ⟨Max.max T' (Max.max Tr ((3 * Tr) / 2 + 1)), ?_, ?_⟩ <;> norm_num at *
    · exact Or.inl hT'.1
    · intro y hy₁ hy₂ hy₃
      have hH : H (y : ℂ) = ∑ m ∈ Finset.range (Kf + 1),
          (iteratedDeriv m G 0 / (m.factorial : ℂ)) * y ^ (((Kf : ℝ) - m) / e : ℂ) := by
        convert hrel (2 * y / 3) (by linarith) (y : ℂ) _ using 1
        · rw [hFG]
          · rw [laurent_G_poly_of_vanishing ρ hρ G Kf hG]
            · rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [← Complex.cpow_nat_mul]
              ring_nf
              rw [Complex.cpow_sub] <;> norm_num
              · ring_nf
                norm_num [Complex.cpow_def_of_ne_zero, show y ≠ 0 by linarith]
                ring_nf
                rw [Complex.log_inv]
                · norm_num [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
                  ring_nf
                · rw [Complex.arg_ofReal_of_nonneg (by linarith)]
                  linarith [Real.pi_pos]
              · linarith
            · intro m hm
              specialize hnp m
              contrapose! hnp
              refine ⟨hnp, fun i hi ↦ ?_⟩
              rw [div_eq_iff (by positivity)] at hi
              nlinarith [show (Kf : ℝ) + 1 ≤ m by norm_cast, show (e : ℝ) ≥ 1 by norm_cast]
            · convert hT'.2 y hy₁ |>.1 using 1
              norm_num [Complex.norm_cpow_of_ne_zero, show y ≠ 0 by linarith]
          · norm_num [Complex.cpow_def]
            split_ifs <;> norm_num [Complex.exp_ne_zero]
            linarith
          · convert hT'.2 y hy₁ |>.1 using 1
            norm_num [Complex.norm_cpow_of_ne_zero, show y ≠ 0 by linarith]
        · norm_num [Complex.normSq, Complex.norm_def]
          ring_nf
          norm_num [show y ≥ 0 by linarith]
      convert congr_arg Complex.re hH using 1
      · rw [hagree y (by linarith)]
        norm_num
      · rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        by_cases hm' : iteratedDeriv m G 0 = 0 <;> simp_all [Complex.cpow_def]
        ring_nf
        obtain ⟨i, hi⟩ := hnp m hm'
        rw [div_eq_iff (by positivity)] at hi
        norm_cast at *
        simp_all
        ring_nf
        rw [show Kf = m + i * e by linarith [Nat.sub_add_cancel hm]]
        norm_num [Complex.exp_re, Complex.exp_im, Complex.log_re, Complex.log_im, show e ≠ 0 by linarith]
        ring_nf
        split_ifs <;>
          simp_all [Complex.exp_re, Complex.exp_im, Complex.log_re, Complex.log_im, mul_assoc,
            mul_comm, mul_left_comm, ne_of_gt (zero_lt_one.trans_le he)]
        ring_nf
        norm_num [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ y), Real.exp_nat_mul,
          Real.exp_log (by linarith : 0 < y)]
        ring
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℝ, ∀ y : ℝ, T ≤ y → g y = q.eval y := by
    use ∑ m ∈ Finset.range (Kf + 1),
      Polynomial.C ((iteratedDeriv m G 0 / (m.factorial : ℂ)).re) * Polynomial.X ^ ((Kf - m) / e)
    simp_all [Polynomial.eval_finset_sum]
  refine ⟨q, fun x hx ↦ ?_⟩
  rw [eq_poly_of_tail_of_analytic T₀ g q T hg hgana hT.1 hq x hx, Polynomial.eval_eq_sum_range]
end DorgeBauer

end KLOS.HilbertQ

end
