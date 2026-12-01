/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/PuiseuxTail.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerAnalytic

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Puiseux tail: polynomial growth of complex branches

Polynomial-growth bound for evaluation of a complex polynomial (`complex_poly_eval_norm_le`),
polynomial growth of a complex root branch `H` (`complex_root_branch_poly_growth`,
`H_poly_growth_on_spheres`), and the removable-pole factor and Laurent sphere identities
used in the Puiseux expansion at infinity.
-/

open Filter Topology

namespace DorgeBauer

/-
**Polynomial-growth bound for a complex polynomial evaluation.**  The complex analogue
of `real_poly_eval_abs_le`: the value `‖p.eval z‖` is bounded by the sum of coefficient
norms times `(1 + ‖z‖) ^ (deg p)`.
-/
lemma complex_poly_eval_norm_le (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖) * (1 + ‖z‖) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine le_trans (norm_sum_le _ _) ?_
  norm_num [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg z]) _ |> le_trans <|
      pow_le_pow_right₀ (by linarith [norm_nonneg z]) <| Finset.mem_range_succ_iff.mp hi)
    (norm_nonneg _)

/-
**Polynomial growth of a complex algebraic branch.**  A complex root `H z` of the monic
specialization `P(z, ·)` grows at most polynomially in `‖z‖`: there are constants `C ≥ 0`
and `N` (depending only on `P`) with `‖H z‖ ≤ C · (1 + ‖z‖) ^ N` for all `z ∈ S`.  This is
the uniform Cauchy root bound applied along the complex branch and is the complex analogue of
`real_root_branch_poly_growth`; it is the growth input controlling the pole order of the
substituted branch at infinity in the Puiseux/Laurent expansion.
-/
lemma complex_root_branch_poly_growth
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (S : Set ℂ) (H : ℂ → ℂ)
    (hroot : ∀ z ∈ S, (P.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z ∈ S, ‖H z‖ ≤ C * (1 + ‖z‖) ^ N := by
  -- Choose `N` as the maximum degree of the coefficients of `P`.
  set N := Finset.sup (Finset.range P.natDegree) (fun i ↦ ((P.coeff i).map (Int.castRingHom ℂ)).natDegree) with hN_def
  -- The coefficients of `P` are bounded by some constant `C`.
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ z ∈ S, ∀ i < P.natDegree,
        ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C * (1 + ‖z‖) ^ N := by
    have h_coeff_bound : ∀ i < P.natDegree, ∃ C_i : ℝ, ∀ z ∈ S,
        ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C_i * (1 + ‖z‖) ^ N := by
      intro i hi
      use ∑ j ∈ Finset.range ((Polynomial.map (Int.castRingHom ℂ) (P.coeff i)).natDegree + 1),
        ‖((Polynomial.map (Int.castRingHom ℂ) (P.coeff i)).coeff j)‖
      intro z hz
      exact (complex_poly_eval_norm_le _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (Finset.le_sup (f := fun i ↦ Polynomial.natDegree (Polynomial.map (Int.castRingHom ℂ) (P.coeff i)))
            (Finset.mem_range.mpr hi)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    choose! C hC using h_coeff_bound
    exact ⟨∑ i ∈ Finset.range P.natDegree, |C i|, fun z hz i hi ↦
      le_trans (hC i hi z hz) (mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self _)
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (C i)) (Finset.mem_range.mpr hi)))
        (by positivity))⟩
  -- Apply the Cauchy root bound to the polynomial `P(z, ·)`.
  have h_cauchy : ∀ z ∈ S, ‖H z‖ ≤ 1 + P.natDegree * C * (1 + ‖z‖) ^ N := by
    intro z hz
    have h_coeff_cauchy : ∀ i < P.natDegree, ‖((P.map (evalIntPolyComplex z)).coeff i)‖ ≤ C * (1 + ‖z‖) ^ N := by
      intro i hi
      specialize hC z hz i hi
      simp_all [Polynomial.coeff_map]
      exact hC
    have := @cauchy_root_bound_max (Polynomial.map (evalIntPolyComplex z) P)
    simp_all [mul_assoc]
    exact this (Polynomial.Monic.map (evalIntPolyComplex z) hP_monic) (hroot z hz) h_coeff_cauchy
  refine ⟨1 + P.natDegree * |C|, N, ?_, ?_⟩
  · positivity
  · intro z hz
    specialize h_cauchy z hz
    cases abs_cases C <;>
      nlinarith [show 0 ≤ (P.natDegree : ℝ) * (1 + ‖z‖) ^ N by positivity,
        show (1 + ‖z‖) ^ N ≥ 1 from one_le_pow₀ (by linarith [norm_nonneg z])]

/-
**The continuation `H` is a genuine root of the complex family on each tail ball.**

The holomorphic continuation `H` of the real branch `g` agrees with `g` on the real ray
(`hagree`) where `g` is a root of the real family (`hroot`).  Since the composed function
`z ↦ (P.map (evalIntPolyComplex z)).eval (H z)` is holomorphic on the ball `ball x (x/2)`
and vanishes on the real segment through its centre (an accumulation set), the identity
theorem forces it to vanish on the whole ball.  This is the analytic continuation of the
algebraic identity off the real axis, and the first step toward the Puiseux analysis.
-/
lemma H_root_on_ball
    (P : Polynomial (Polynomial ℤ))
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (x : ℝ) (hx : T₁ ≤ x) :
    ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
      (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
  have hF_root_real : ∀ y : ℝ, x - x / 2 < y ∧ y < x + x / 2 →
      (P.map (evalIntPolyComplex (y : ℂ))).eval (H (y : ℂ)) = 0 := by
    intros y hy
    rw [hagree y (by linarith)]
    convert congr_arg ((↑) : ℝ → ℂ)
        (hroot y (by linarith [show (T₀ : ℝ) ≤ y by linarith])) using 1
    norm_num [evalIntPolyComplex_ofReal]
    all_goals simp
  have hF_zero : AnalyticOnNhd ℂ (fun z : ℂ ↦ (P.map (evalIntPolyComplex z)).eval (H z))
      (Metric.ball (x : ℂ) (x / 2)) := by
    refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (x : ℂ) (x / 2)) := (hcont x hx).differentiableOn
    exact (evalIntPolyComplex_eval_contDiff P |> ContDiff.differentiable <| by norm_num) |>
      Differentiable.comp_differentiableOn <| differentiableOn_id.prodMk hH_diff
  apply hF_zero.eqOn_zero_of_preconnected_of_frequently_eq_zero (z₀ := (x : ℂ))
  · exact convex_ball _ _ |> Convex.isPreconnected
  · exact Metric.mem_ball_self (by linarith)
  · rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro ε ε_pos
    refine ⟨↑ (x + Min.min ε (x / 2) / 2), ?_, ?_⟩ <;> norm_num
    · refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg (by linarith [show 0 ≤ min ε (x / 2) from le_min ε_pos.le (by linarith)])]
        linarith [min_le_left ε (x / 2), min_le_right ε (x / 2)]
      · linarith [show 0 < min ε (x / 2) from lt_min ε_pos (by linarith)]
    · have hmin_pos : 0 < Min.min ε (x / 2) := lt_min ε_pos (by linarith)
      convert hF_root_real (x + Min.min ε (x / 2) / 2)
        ⟨by linarith, by linarith [min_le_left ε (x / 2), min_le_right ε (x / 2)]⟩ using 1
      norm_num

/-
**Polynomial growth of the continuation on the tail spheres.**

Combining `H_root_on_ball` (H is a root of the complex family on the balls) with
`complex_root_branch_poly_growth` (a complex algebraic branch grows at most polynomially),
the continuation `H` obeys a uniform bound `‖H z‖ ≤ C · (1 + ‖z‖) ^ N` on every tail sphere
`sphere x (x/2)` (x ≥ T₁), since each such sphere lies in the closure of `ball x (x/2)`
where `H` is a root of the family.  This is the growth input controlling the pole order of
the branch at infinity in the Puiseux/Laurent step.
-/
lemma H_poly_growth_on_spheres
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2), ‖H z‖ ≤ C * (1 + ‖z‖) ^ N := by
  -- By `H_root_on_ball`, `H` is a root of the complex family on each `closedBall (x : ℂ) (x / 2)` for `x ≥ T₁`.
  have hH_root : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2),
      (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
    intros x hx z hz
    have hroot_ball : ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0 :=
      H_root_on_ball P T₀ g hroot T₁ H hT1a hT1b hcont hagree x hx
    have hcont_eval : ContinuousOn (fun z ↦ (P.map (evalIntPolyComplex z)).eval (H z))
        (Metric.closedBall (x : ℂ) (x / 2)) := by
      have hcont_H : ContinuousOn H (Metric.closedBall (x : ℂ) (x / 2)) := by
        convert hcont x hx |> DiffContOnCl.continuousOn using 1
        rw [closure_ball _ (by linarith)]
      have hcont_pair : ContinuousOn (fun p : ℂ × ℂ ↦ (P.map (evalIntPolyComplex p.1)).eval p.2)
          (Metric.closedBall (x : ℂ) (x / 2) ×ˢ Set.univ) :=
        evalIntPolyComplex_eval_contDiff P |> ContDiff.continuous |> Continuous.continuousOn
      exact hcont_pair.comp (continuousOn_id.prodMk hcont_H) fun z hz ↦ ⟨hz, Set.mem_univ _⟩
    have heval_zero : ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0 := by
      intro z hz
      have h_seq : ∃ seq : ℕ → ℂ, (∀ n, seq n ∈ Metric.ball (x : ℂ) (x / 2)) ∧
          Filter.Tendsto seq Filter.atTop (nhds z) := by
        have hz_clos : z ∈ closure (Metric.ball (x : ℂ) (x / 2)) := by
          rw [closure_ball] <;> norm_num [show x ≠ 0 by linarith] at *
          simp_all
        rwa [mem_closure_iff_seq_limit] at hz_clos
      obtain ⟨seq, hseq₁, hseq₂⟩ := h_seq
      refine tendsto_nhds_unique (hcont_eval.continuousWithinAt hz |> fun h ↦
          h.tendsto.comp <| Filter.tendsto_inf.mpr ⟨hseq₂, Filter.tendsto_principal.mpr <|
            Filter.Eventually.of_forall fun n ↦ by
              simpa using hseq₁ n |> fun h ↦ Metric.mem_closedBall.mpr <| le_of_lt h⟩)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      simp_all
    exact heval_zero z hz
  obtain ⟨C, N, hC, hCbound⟩ := DorgeBauer.complex_root_branch_poly_growth P hP_monic hP_deg
    { z : ℂ | ∃ x : ℝ, T₁ ≤ x ∧ z ∈ Metric.closedBall (x : ℂ) (x / 2) } H
    (fun z ⟨x, hx₁, hx₂⟩ ↦ hH_root x hx₁ z hx₂)
  exact ⟨C, N, hC, fun x hx z hz ↦ hCbound z ⟨x, hx, Metric.sphere_subset_closedBall hz⟩⟩

/-
**Removable-singularity factorisation of a finite-order pole.**

If `F` is holomorphic on a punctured disk `{ w | 0 < ‖w‖ < ρ }` and obeys a finite-order pole
bound `‖F w‖ ≤ Cf / ‖w‖ ^ Kf`, then `w ↦ w ^ Kf · F w` is bounded near `0`, so Riemann's
removable-singularity theorem produces a genuinely holomorphic `G` on the *full* disk
`ball 0 ρ` with `F w = G w / w ^ Kf` on the punctured disk.  This is the analytic core of the
convergent-Laurent step: `G` then has an ordinary convergent power series, whose first `Kf`
coefficients form the finite principal part of `F`.
-/
lemma removable_pole_factor
    (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ)
    (hρ : 0 < ρ) (_hCf : 0 ≤ Cf)
    (hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (hFgrow : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ) ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → F w = G w / w ^ Kf) := by
  refine ⟨Function.update (fun w ↦ w ^ Kf * F w) 0 (limUnder (nhdsWithin 0 { 0 } ᶜ) (fun w ↦ w ^ Kf * F w)), ?_, ?_⟩
  · refine DifferentiableOn.analyticOnNhd ?_ (Metric.isOpen_ball)
    refine Complex.differentiableOn_update_limUnder_of_bddAbove ?_ ?_ ?_
    · exact Metric.ball_mem_nhds _ hρ
    · refine DifferentiableOn.mul (differentiableOn_pow _) (hFan.differentiableOn.mono ?_)
      exact fun x hx ↦ ⟨norm_pos_iff.mpr hx.2, by simpa using hx.1⟩
    · refine ⟨Cf, Set.forall_mem_image.2 fun w hw ↦ ?_⟩
      simp_all
      refine le_trans (mul_le_mul_of_nonneg_left (hFgrow w hw.2 hw.1) (by positivity)) ?_
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hw.2))]
  · intro w hw₁ hw₂
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw₁
    rw [Function.update_of_ne hw0, mul_div_cancel_left₀ _ (pow_ne_zero _ hw0)]

/-
**`cpow` term identity for the Puiseux substitution.**

For `z` in the right half-plane (`0 < z.re`) and `e ≥ 1`, writing `w = z⁻¹ ^ (1/e)`, the ratio
of natural powers `w^j / w^Kf` equals `z ^ ((Kf - j)/e)` (a real exponent, as a complex power).
This is the algebraic core of re-expressing the `w`-Laurent expansion as a `z`-Puiseux one.
-/
lemma laurent_cpow_term (z : ℂ) (hz : 0 < z.re) (e : ℕ) (_he : 1 ≤ e) (j Kf : ℕ) :
    (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ j / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf
      = z ^ ((((Kf : ℝ) - j) / e : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul]
  rw [Complex.cpow_def_of_ne_zero, Complex.cpow_def_of_ne_zero] <;> norm_num [hz0]
  rw [← Complex.exp_sub, Complex.log_inv]
  · ring_nf
    rw [Complex.cpow_def_of_ne_zero hz0]
    ring_nf
  · grind only [Complex.arg_eq_pi_iff]

/-
**Division/substitution identity.**

Algebraic manipulation turning a Taylor expansion of `G(w)` (with `w = z⁻¹ ^ (1/e)`) divided by
`w^Kf` into a `z`-Puiseux sum with real exponents `(Kf - m)/e`.
-/
lemma laurent_sphere_identity (e Kf n : ℕ) (he : 1 ≤ e) (c : ℕ → ℂ) (Rw Gval : ℂ)
    (z : ℂ) (hz : 0 < z.re)
    (hG : Gval = (∑ m ∈ Finset.range n, c m * (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ m)
        + (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ n * Rw) :
    Gval / (z⁻¹ ^ ((e : ℂ)⁻¹)) ^ Kf
      = (∑ m ∈ Finset.range n, c m * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ))
        + z ^ ((((Kf : ℝ) - n) / e : ℝ) : ℂ) * Rw := by
  rw [hG, add_div, Finset.sum_div]
  grind only [laurent_cpow_term]

/-
**An analytic function whose high Taylor coefficients vanish is a polynomial.**

If `G` is analytic on `ball 0 ρ` and `iteratedDeriv m G 0 = 0` for all `m > Kf`, then on the
whole ball `G` equals its degree-`≤ Kf` Taylor polynomial.
-/
lemma laurent_G_poly_of_vanishing (ρ : ℝ) (_hρ : 0 < ρ) (G : ℂ → ℂ) (Kf : ℕ)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ))
    (hvan : ∀ m : ℕ, Kf < m → iteratedDeriv m G 0 = 0) :
    ∀ w : ℂ, ‖w‖ < ρ →
      G w = ∑ m ∈ Finset.range (Kf + 1),
        (iteratedDeriv m G 0 / (m.factorial : ℂ)) * w ^ m := by
  intro w hw
  have := Complex.taylorSeries_eq_on_ball hG.differentiableOn
    (show w ∈ Metric.ball 0 ρ by simpa using hw)
  rw [← this, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [div_eq_inv_mul, mul_comm, mul_left_comm]
  · intro n hn
    rw [hvan n (by simpa using hn)]
    simp

end DorgeBauer

end KLOS.HilbertQ

end
