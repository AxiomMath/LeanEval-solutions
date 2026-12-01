module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Parameter choices for Chowla's theorem

Existence of positive exponent savings and degree-slack parameters (`exists_chowla_parameters`, `exists_chowla_parameters_of_nat`) under the strict field-size condition `c^2 < q`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

/-- A strict square threshold persists under a sufficiently small positive
perturbation of the exponent appearing in the character-sum parameter bound. -/
theorem exists_positive_exponent_saving {B q : ℝ} (hB : 0 < B) (hq : B ^ 2 < q) :
    ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧ B ^ (2 / (1 - 2 * β)) < q := by
  have hc : ContinuousAt (fun β : ℝ ↦ B ^ (2 / (1 - 2 * β))) 0 := by
    apply ContinuousAt.rpow continuousAt_const
    · exact continuousAt_const.div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
    · exact Or.inl hB.ne'
  have he : ∀ᶠ β : ℝ in nhds 0, B ^ (2 / (1 - 2 * β)) < q := by
    apply hc.eventually_lt continuousAt_const
    simpa using hq
  obtain ⟨r, hr, hrall⟩ := Metric.eventually_nhds_iff.mp he
  let β : ℝ := min r (1 / 2) / 2
  have hm : 0 < min r (1 / 2 : ℝ) := lt_min hr (by norm_num)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβr : β < r := by
    have := min_le_left r (1 / 2 : ℝ)
    dsimp [β]
    linarith
  have hβhalf : β < 1 / 2 := by
    have := min_le_right r (1 / 2 : ℝ)
    dsimp [β]
    linarith
  refine ⟨β, hβ, hβhalf, hrall ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hβ] using hβr

/-- Equal positive degree-slack parameters simplify the minimum in the affine
Chowla field-size threshold. -/
theorem chowla_parameter_min_self {L : ℝ} (hL : 0 < L) :
    min (L / (L + 2)) (L * L / (L + L)) = L / (L + 2) := by
  have hden : 0 < L + 2 := by positivity
  have he : L * L / (L + L) = L / 2 := by
    field_simp
    ring
  rw [he, min_eq_left_iff]
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg L]

/-- The strict benchmark field-size condition admits positive parameters in
Proposition 4.3's numerical threshold. This is only the analytic parameter choice. -/
theorem exists_chowla_parameters {c q : ℝ} (hc : 1 < c) (hq : c ^ 2 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ β : ℝ,
      0 < β ∧ β < 1 / 2 ∧
      (c / min (ε / (ε + 2)) (ε * δ / (ε + δ))) ^ (2 / (1 - 2 * β)) < q := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hq0 : 0 < q := lt_of_le_of_lt (sq_nonneg c) hq
  have hcs : c < Real.sqrt q := Real.lt_sqrt_of_sq_lt hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  let L : ℝ := 4 * c / (Real.sqrt q - c)
  let B : ℝ := (c + Real.sqrt q) / 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBs : B < Real.sqrt q := by dsimp [B]; linarith
  have hBq : B ^ 2 < q := by
    have hprod := mul_pos (sub_pos.mpr hBs) (add_pos hs hB)
    nlinarith [Real.sq_sqrt hq0.le]
  have hbase : c / (L / (L + 2)) = B := by
    rw [div_div_eq_mul_div]
    apply (div_eq_iff hL.ne').mpr
    dsimp [L, B]
    field_simp [sub_ne_zero.mpr hcs.ne']
    ring
  obtain ⟨β, hβ, hβhalf, hbound⟩ := exists_positive_exponent_saving hB hBq
  refine ⟨L, hL, L, hL, β, hβ, hβhalf, ?_⟩
  rw [chowla_parameter_min_self hL, hbase]
  exact hbound

/-- Natural characteristic and form-count specialization of the parameter choice. -/
theorem exists_chowla_parameters_of_nat {p k : ℕ} {q : ℝ}
    (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : (p : ℝ) ^ 2 * (k : ℝ) ^ 2 * (Real.exp 1) ^ 2 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ β : ℝ,
      0 < β ∧ β < 1 / 2 ∧
      ((p : ℝ) * (k : ℝ) * Real.exp 1 /
        min (ε / (ε + 2)) (ε * δ / (ε + δ))) ^ (2 / (1 - 2 * β)) < q := by
  apply exists_chowla_parameters
  · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpk : (2 : ℝ) ≤ (p : ℝ) * k := by
      calc
        2 = (2 : ℝ) * 1 := by norm_num
        _ ≤ (p : ℝ) * k := mul_le_mul hp' hk' (by norm_num) (by positivity)
    have hexp : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    have hprod := le_mul_of_one_le_right (by positivity : 0 ≤ (p : ℝ) * k) hexp
    linarith
  · convert hq using 1
    ring

end ChowlaAndTwinPrimeOverFqT
