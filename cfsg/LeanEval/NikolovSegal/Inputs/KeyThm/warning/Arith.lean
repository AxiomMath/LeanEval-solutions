module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Arithmetic for the footprint bound -/

public section

namespace NikolovSegal.KeyThm.Warning

theorem prod_sub_ge {ι : Type*} [Fintype ι] (q D : ℕ) (hq : 2 ≤ q) (a : ι → ℕ)
    (ha : ∀ i, a i < q) (hsum : ∑ i, a i ≤ D * (q - 1)) :
    q ^ (Fintype.card ι - D) ≤ ∏ i, (q - a i) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set t : ι → ℝ := fun i => (a i : ℝ) / ((q : ℝ) - 1) with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have ht1 : ∀ i, t i ≤ 1 := by
    intro i
    rw [ht]; dsimp only
    rw [div_le_one hqm]
    have : (a i : ℝ) + 1 ≤ q := by exact_mod_cast ha i
    linarith
  have hfac : ∀ i, (q : ℝ) ^ (1 - t i) ≤ ((q - a i : ℕ) : ℝ) := by
    intro i
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t i) (w₂ := t i)
      (p₁ := q) (p₂ := 1) (by linarith [ht1 i]) (ht0 i) (by linarith) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at h
    have hcast : ((q - a i : ℕ) : ℝ) = q - a i := by
      rw [Nat.cast_sub (ha i).le]
    rw [hcast]
    refine h.trans (le_of_eq ?_)
    rw [ht]; dsimp only
    field_simp
    ring
  have hprod : (q : ℝ) ^ ((Fintype.card ι : ℝ) - ∑ i, t i) ≤ ((∏ i, (q - a i) : ℕ) : ℝ) := by
    have : (q : ℝ) ^ ((Fintype.card ι : ℝ) - ∑ i, t i) = ∏ i, (q : ℝ) ^ (1 - t i) := by
      rw [← Real.rpow_sum_of_pos (by linarith)]
      congr 1
      simp [Finset.sum_sub_distrib]
    rw [this, Nat.cast_prod]
    gcongr with i _
    exact hfac i
  have hsumt : ∑ i, t i ≤ D := by
    rw [ht]; dsimp only
    rw [← Finset.sum_div, div_le_iff₀ hqm]
    have : ((∑ i, a i : ℕ) : ℝ) ≤ ((D * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast at this
    rw [Nat.cast_sub (by omega : 1 ≤ q)] at this
    simpa [Nat.cast_sum] using this
  by_cases hD : Fintype.card ι ≤ D
  · rw [Nat.sub_eq_zero_of_le hD, pow_zero]
    apply Finset.one_le_prod'
    intro i _; have := ha i; omega
  · replace hD := not_le.1 hD
    have h1 : ((q ^ (Fintype.card ι - D) : ℕ) : ℝ) ≤ ((∏ i, (q - a i) : ℕ) : ℝ) := by
      refine le_trans ?_ hprod
      have : ((q ^ (Fintype.card ι - D) : ℕ) : ℝ) = (q : ℝ) ^ (((Fintype.card ι - D : ℕ)) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      rw [this]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      rw [Nat.cast_sub hD.le]
      linarith
    exact_mod_cast h1

end NikolovSegal.KeyThm.Warning
