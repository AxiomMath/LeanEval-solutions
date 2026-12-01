module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BinomialCharacterBound
public import LeanEval.Chowla.ChowlaDraft.ChowlaParameters

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Strict numerical slack for the fixed-data derivative-fiber argument. -/

namespace ChowlaAndTwinPrimeOverFqT

/-- The exact benchmark threshold admits an interval-to-modulus ratio strictly below
`1/(p*k)` and a positive character-saving exponent. -/
theorem exists_fixed_chowla_parameters {p k : ℕ} {q : ℝ}
    (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hq : (p : ℝ)^2 * (k : ℝ)^2 * (Real.exp 1)^2 < q) :
    ∃ η β : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < β ∧ β < 1/2 ∧
      η*(k : ℝ) < 1/(p : ℝ) ∧ Real.exp 1/η ≤ q^((1 : ℝ)/2-β) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  let c := (p : ℝ)*(k : ℝ)*Real.exp 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcq : c^2 < q := by convert hq using 1; dsimp [c]; ring
  have hq0 : 0 < q := lt_of_le_of_lt (sq_nonneg c) hcq
  have hcs : c < Real.sqrt q := Real.lt_sqrt_of_sq_lt hcq
  let B := (c+Real.sqrt q)/2
  have hcB : c < B := by dsimp [B]; linarith
  have hB : 0 < B := hc.trans hcB
  have hBs : B < Real.sqrt q := by dsimp [B]; linarith
  have hBq : B^2 < q := by
    nlinarith [Real.sq_sqrt hq0.le]
  let η := Real.exp 1 / B
  have hη : 0 < η := div_pos he hB
  have hec : Real.exp 1 ≤ c := by
    have hpk : (1 : ℝ) ≤ (p : ℝ)*k := by nlinarith
    dsimp [c]
    nlinarith
  have hη1 : η ≤ 1 := (div_le_one hB).mpr (hec.trans hcB.le)
  have hηk : η*(k : ℝ) < 1/(p : ℝ) := by
    apply (lt_div_iff₀ hp0).mpr
    convert (div_lt_one hB).mpr hcB using 1; dsimp [η, c]; ring
  have heη : Real.exp 1 / η = B := by
    dsimp [η]
    field_simp
  obtain ⟨β, hβ, hβhalf, hfield⟩ := exists_positive_exponent_saving hB hBq
  refine ⟨η, β, hη, hη1, hβ, hβhalf, hηk, ?_⟩
  apply exp_div_le_rpow_of_field_bound hη hβhalf
  simpa only [heη] using hfield.le

end ChowlaAndTwinPrimeOverFqT
