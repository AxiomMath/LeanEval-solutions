module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

/-- A sixth-power bound gives a linear bound with a constant uniform in both variables. -/
theorem le_max_mul_of_pow_six_le {x W K : ℝ} (_hx : 0 ≤ x) (hW : 0 ≤ W)
    (h : x ^ 6 ≤ K * W ^ 6) : x ≤ max 1 K * W := by
  have hC : 1 ≤ max 1 K := le_max_left _ _
  have hC0 : 0 ≤ max 1 K := le_trans zero_le_one hC
  have hK : K ≤ (max 1 K) ^ 6 :=
    (le_max_right _ _).trans (le_self_pow₀ hC (by decide))
  apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) (mul_nonneg hC0 hW)
  calc
    x ^ 6 ≤ K * W ^ 6 := h
    _ ≤ (max 1 K) ^ 6 * W ^ 6 := mul_le_mul_of_nonneg_right hK (pow_nonneg hW _)
    _ = (max 1 K * W) ^ 6 := (mul_pow _ _ _).symm

/-- The analytic conductor factors into its modulus and height contributions. -/
theorem conductor_rpow (q : ℕ) (t a : ℝ) :
    ((q : ℝ) * (1 + |t|)) ^ a = (q : ℝ) ^ a * (1 + |t|) ^ a := by
  exact Real.mul_rpow (Nat.cast_nonneg q) (by positivity)

/-- The sixth power of the Weyl weight has exponent `1 + 6 * ε`. -/
theorem weyl_weight_pow_six (q : ℕ) (t ε : ℝ) :
    ((q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε)) ^ 6 =
      (q : ℝ) ^ (1 + 6 * ε) * (1 + |t|) ^ (1 + 6 * ε) := by
  have he : (1 / 6 + ε) * ((6 : ℕ) : ℝ) = 1 + 6 * ε := by ring
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + |t|), he]

/-- The exact target follows from a uniform sixth-power estimate.

The analytic estimate is an explicit hypothesis; this theorem only supplies the elementary
endpoint and preserves the required order of the uniform quantifiers.
-/
theorem corollary_1_3_of_sixth_power_bound (ε : ℝ) (_hε : 0 < ε)
    (hSixth : ∃ K : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
          K * (q : ℝ) ^ (1 + 6 * ε) * (1 + |t|) ^ (1 + 6 * ε)) :
    ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ≤
          C * q ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by
  obtain ⟨K, hK⟩ := hSixth
  refine ⟨max 1 K, ?_⟩
  intro q hq inst χ hχ t
  have h : ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
      K * ((q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε)) ^ 6 := by
    rw [weyl_weight_pow_six]
    simpa only [mul_assoc] using hK q hq χ hχ t
  have hW : 0 ≤ (q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by
    positivity
  simpa only [mul_assoc] using le_max_mul_of_pow_six_le (norm_nonneg _) hW h

end DirichletWeylBound
