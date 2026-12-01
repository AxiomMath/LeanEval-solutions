module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HighHeightDecay

/-- Above the actual high-height threshold, any nonnegative conductor power
is a height power. The threshold exponent stays independent of all losses. -/
theorem conductor_power_le {q T δ P : ℝ} (hq : 1 ≤ q) (_hT : 1 ≤ T)
    (hδ : 0 < δ) (hcut : q ^ δ ≤ T) (hP : 0 ≤ P) :
    q ^ P ≤ T ^ (P / δ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ q ^ δ) hcut
    (div_nonneg hP hδ.le)
  rw [← Real.rpow_mul hq0.le] at h
  convert h using 1
  congr 1
  field_simp

/-- A polynomial conductor and height loss is absorbed by a sufficiently high
power of the fixed width T^ε. This records the precise required order. -/
theorem polynomial_decay {q T δ ε P Q M : ℝ} {N : ℕ}
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hδ : 0 < δ) (_hε : 0 < ε)
    (hcut : q ^ δ ≤ T) (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hN : P / δ + Q + M * (1 + 1 / δ) ≤ ε * N) :
    q ^ P * T ^ Q * (T ^ ε) ^ (-(N : ℝ)) ≤ (q * T) ^ (-M) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hpow := conductor_power_le hq hT hδ hcut hP
  have hcond : q * T ≤ T ^ (1 + 1 / δ) := by
    calc
      q * T ≤ T ^ (1 / δ) * T := by
        simpa using mul_le_mul_of_nonneg_right
          (conductor_power_le hq hT hδ hcut (by norm_num : (0 : ℝ) ≤ 1)) hT0.le
      _ = _ := by rw [Real.rpow_add hT0, Real.rpow_one]; ring
  calc
    _ ≤ T ^ (P / δ) * T ^ Q * (T ^ ε) ^ (-(N : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = T ^ (P / δ + Q - ε * N) := by
      rw [← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
      congr 1
      ring
    _ ≤ T ^ (-(M * (1 + 1 / δ))) :=
      Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = (T ^ (1 + 1 / δ)) ^ (-M) := by
      rw [← Real.rpow_mul hT0.le]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mul_pos hq0 hT0) hcond (by linarith)

/-- The differentiability/decay order may be chosen after a fixed positive
width exponent, uniformly over all q and T in the high-height region. -/
theorem exists_order {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (P Q M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ q T : ℝ, 1 ≤ q → 1 ≤ T → q ^ δ ≤ T →
      q ^ P * T ^ Q * (T ^ ε) ^ (-(N : ℝ)) ≤ (q * T) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((P / δ + Q + M * (1 + 1 / δ)) / ε)
  refine ⟨N, fun q T hq hT hcut => polynomial_decay hq hT hδ hε hcut hP hM ?_⟩
  exact (div_le_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)

end DirichletWeylBound.HighHeightDecay
