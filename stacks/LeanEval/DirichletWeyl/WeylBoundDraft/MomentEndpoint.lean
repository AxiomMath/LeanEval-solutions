module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentDefinitions
public import LeanEval.DirichletWeyl.WeylBoundDraft.Endpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.Cases
public import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

/-- The loss from Gaussian extraction and moment assembly fits within the sixth-power exponent. -/
theorem moment_exponent_budget {q H ε : ℝ} (hq : 1 ≤ q) (hH : 1 ≤ H) (hε : 0 < ε) :
    (q * H) ^ ε * (q ^ (1 + ε) * (H ^ (1 + ε) + q ^ ε)) ≤
      2 * q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hq2 : q ^ ε * q ^ (1 + ε) = q ^ (1 + 2 * ε) := by
    rw [← Real.rpow_add hqp]
    congr 1
    ring
  have hH2 : H ^ ε * H ^ (1 + ε) = H ^ (1 + 2 * ε) := by
    rw [← Real.rpow_add hHp]
    congr 1
    ring
  have hq3 : q ^ (1 + 2 * ε) * q ^ ε = q ^ (1 + 3 * ε) := by
    rw [← Real.rpow_add hqp]
    congr 1
    ring
  have hfirst : q ^ (1 + 2 * ε) * H ^ (1 + 2 * ε) ≤
      q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) := by
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
      (Real.rpow_nonneg hH0 _) (Real.rpow_nonneg hq0 _)
  have hsecond : q ^ (1 + 3 * ε) * H ^ ε ≤
      q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) := by
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith))
      (Real.rpow_nonneg hH0 _) (Real.rpow_nonneg hq0 _)
  calc
    (q * H) ^ ε * (q ^ (1 + ε) * (H ^ (1 + ε) + q ^ ε)) =
        (q ^ ε * q ^ (1 + ε)) * (H ^ ε * H ^ (1 + ε)) +
          ((q ^ ε * q ^ (1 + ε)) * q ^ ε) * H ^ ε := by
      rw [Real.mul_rpow hq0 hH0]
      ring
    _ = q ^ (1 + 2 * ε) * H ^ (1 + 2 * ε) + q ^ (1 + 3 * ε) * H ^ ε := by
      rw [hq2, hH2, hq3]
    _ ≤ q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) +
        q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) := add_le_add hfirst hsecond
    _ = 2 * q ^ (1 + 6 * ε) * H ^ (1 + 6 * ε) := by ring

/-- The two explicit analytic moment inputs give the uniform nonprincipal sixth-power bound. -/
theorem nonprincipal_sixth_power_bound_of_moments
    (hExtract : WeightedPointwiseExtraction) (hMoment : GaussianMomentBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (_hχ1 : χ ≠ 1) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
          K * (q : ℝ) ^ (1 + 6 * ε) * (1 + |t|) ^ (1 + 6 * ε) := by
  obtain ⟨C, hC, hExtractC⟩ := hExtract ε hε
  obtain ⟨B, hB, hMomentB⟩ := hMoment
  obtain ⟨A, hA, hMomentA⟩ := hMomentB ε hε (ε / B) (div_pos hε hB)
  refine ⟨2 * C * A, by positivity, ?_⟩
  intro q hq inst χ hχ hχ1 t
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hH1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hM := (hMomentA q hq χ hχ hχ1 t).2
  rw [div_mul_cancel₀ ε (ne_of_gt hB)] at hM
  calc
    ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
        C * ((q : ℝ) * (1 + |t|)) ^ ε * (1 + gaussianSixthMoment q χ t) :=
      hExtractC q hq χ hχ hχ1 t
    _ ≤ C * ((q : ℝ) * (1 + |t|)) ^ ε *
        (A * (q : ℝ) ^ (1 + ε) * ((1 + |t|) ^ (1 + ε) + (q : ℝ) ^ ε)) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = (C * A) * (((q : ℝ) * (1 + |t|)) ^ ε *
        ((q : ℝ) ^ (1 + ε) * ((1 + |t|) ^ (1 + ε) + (q : ℝ) ^ ε))) := by ring
    _ ≤ (C * A) * (2 * (q : ℝ) ^ (1 + 6 * ε) * (1 + |t|) ^ (1 + 6 * ε)) :=
      mul_le_mul_of_nonneg_left (moment_exponent_budget hq1 hH1 hε) (mul_nonneg hC hA)
    _ = (2 * C * A) * (q : ℝ) ^ (1 + 6 * ε) * (1 + |t|) ^ (1 + 6 * ε) := by ring

/-- Conditional endpoint for the exact benchmark. The three remaining analytic obligations
are explicit hypotheses, including the separate modulus-one zeta estimate. -/
theorem corollary_1_3_of_moment_inputs
    (hExtract : WeightedPointwiseExtraction) (hMoment : GaussianMomentBound)
    (hZeta : ZetaWeylBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ≤
          C * q ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by
  apply corollary_of_nonprincipal_and_zeta ε ?_ (hZeta ε hε)
  obtain ⟨K, _hK0, hK⟩ := nonprincipal_sixth_power_bound_of_moments hExtract hMoment ε hε
  refine ⟨max 1 K, ?_⟩
  intro q hq inst χ hχ hχ1 t
  have h : ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
      K * ((q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε)) ^ 6 := by
    rw [weyl_weight_pow_six]
    simpa only [mul_assoc] using hK q hq χ hχ hχ1 t
  have hW : 0 ≤ (q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by positivity
  simpa only [mul_assoc] using le_max_mul_of_pow_six_le (norm_nonneg _) hW h

end DirichletWeylBound
