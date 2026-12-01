module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentBasics
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GlobalMomentReduction

open Complex MeasureTheory

/-- A crude global moment estimate requiring neither primitivity nor cube-freeness. -/
theorem crude_global_moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    (∫ u in -T..T, weightedSixth q χ u) ≤
      (2 * 14 ^ 6 : ℝ) * (q : ℝ) ^ 6 * T ^ 7 := by
  have hTpos : 0 < T := by linarith
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (-T) T) :
      weightedSixth q χ u ≤ (14 * (q : ℝ) * T) ^ 6 := by
    apply (weightedSixth_le_unweighted χ u).trans
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hh := norm_LFunction_le_linear_on_strip χ hχ
      (s := 1 / 2 + I * u) (by norm_num) (by norm_num)
    have huabs : |u| ≤ T := abs_le.mpr hu
    norm_num at hh
    nlinarith
  have hh := intervalIntegral.integral_mono_on (by linarith : -T ≤ T)
    (intervalIntegrable_weightedSixth χ (-T) T)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (14 * (q : ℝ) * T) ^ 6) volume (-T) T)
    hbound
  rw [intervalIntegral.integral_const] at hh
  apply hh.trans_eq
  simp only [smul_eq_mul]
  ring

lemma modulus_le_height_pow {q : ℕ} {T : ℝ}
    (h : (q : ℝ) ^ (1 / 13 : ℝ) ≤ T) : (q : ℝ) ≤ T ^ 13 := by
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) h 13
  have he : ((q : ℝ) ^ (1 / 13 : ℝ)) ^ 13 = (q : ℝ) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 13 : ℝ)) 13,
      ← Real.rpow_mul (Nat.cast_nonneg q)]
    norm_num
  rwa [he] at hh

/-- Polynomial vertical growth supplies the entire high-height global range. -/
theorem high_global_moment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) (hhigh : (q : ℝ) ^ (1 / 13 : ℝ) ≤ T) :
    (∫ u in -T..T, weightedSixth q χ u) ≤ (2 * 14 ^ 6 : ℝ) * (q : ℝ) * T ^ 72 := by
  have hT0 : 0 ≤ T := by linarith
  have hq := modulus_le_height_pow hhigh
  have hq5 : (q : ℝ) ^ 5 ≤ T ^ 65 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 5
    simpa only [← pow_mul] using hh
  apply (crude_global_moment χ hχ hT).trans
  calc
    _ = (2 * 14 ^ 6 : ℝ) * (q : ℝ) * ((q : ℝ) ^ 5 * T ^ 7) := by ring
    _ ≤ (2 * 14 ^ 6 : ℝ) * (q : ℝ) * (T ^ 65 * T ^ 7) := by gcongr
    _ = _ := by ring

/-- Only the low-height global range requires a sharp conductor estimate. -/
def LowHeightGlobalMomentBound : Prop :=
  ∃ B : ℝ, 2 < B ∧ ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 1 ≤ T → T ≤ (q : ℝ) ^ (1 / 13 : ℝ) →
      (∫ u in -T..T, weightedSixth q χ u) ≤ A * (q : ℝ) ^ (1 + η) * T ^ B

theorem globalMomentBound_of_low_height (h : LowHeightGlobalMomentBound) :
    WeightedGlobalMomentBound := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨max B 72, lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro η hη
  obtain ⟨A, hA, h⟩ := h η hη
  refine ⟨max A (2 * 14 ^ 6), le_trans hA (le_max_left _ _), ?_⟩
  intro q hq _ χ hχp hχ T hT
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hT0 : 0 ≤ T := by linarith
  by_cases hlow : T ≤ (q : ℝ) ^ (1 / 13 : ℝ)
  · apply (h q hq χ hχp hχ T hT hlow).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _))
      (by positivity) (by positivity)
  · have hh := high_global_moment χ hχ hT (le_of_lt (lt_of_not_ge hlow))
    apply hh.trans
    have hqpow : (q : ℝ) ≤ (q : ℝ) ^ (1 + η) := by
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hqone (by linarith)
    have hTpow : T ^ 72 ≤ T ^ (max B 72) := by
      rw [← Real.rpow_natCast T 72]
      exact Real.rpow_le_rpow_of_exponent_le hT (le_max_right _ _)
    exact mul_le_mul (mul_le_mul (le_max_right _ _) hqpow hq0 (by positivity))
      hTpow (by positivity) (by positivity)

end DirichletWeylBound.GlobalMomentReduction
