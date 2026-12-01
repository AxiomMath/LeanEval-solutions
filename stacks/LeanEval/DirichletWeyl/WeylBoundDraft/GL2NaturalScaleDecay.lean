module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeightFullDerivative
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2NaturalScaleTrade

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GL2NaturalScaleDecay

open Complex

/-- Full GL2 derivative decay, with any natural order including zero. -/
lemma exists_weighted_deriv (r : ℕ) (hr : 1 ≤ r) (k A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      (1 + y / (1 + |t|)^r)^A * (y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ r t) y‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := GL2AFEWeightFullDerivative.exists_iteratedDeriv_full_decay r hr k
    ((A : ℝ) + 1) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro q χ t y hy
  have hbase : 1 ≤ 1 + y / (1 + |t|)^r := le_add_of_nonneg_right (by positivity)
  have hpos : 0 < 1 + y / (1 + |t|)^r := by positivity
  have h := (hb q χ t y hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hbase (show -((A : ℝ) + 1) ≤ -(A : ℝ) by linarith)) hC.le)
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv] at h
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos hpos A)).mp h

/-- Natural-scale y weights cost only a scaled spectral moment, with no new power of T. -/
theorem exists_scaled_deriv (r : ℕ) (hr : 1 ≤ r) (k A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t y : ℝ), 1 ≤ T → 0 < y →
      (1 + y / T^r)^A * (y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ r t) y‖) ≤
        C * (1 + |t| / T)^(r*A) := by
  obtain ⟨C, hC, hb⟩ := exists_weighted_deriv r hr k A
  refine ⟨C, hC, ?_⟩
  intro q χ T t y hT hy
  have hT0 : 0 < T := by linarith
  calc
    _ ≤ ((1 + y / (1 + |t|)^r)^A * (1 + |t| / T)^(r*A)) *
        (y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ r t) y‖) :=
      mul_le_mul_of_nonneg_right (scale_trade r A hT hy t) (by positivity)
    _ = ((1 + y / (1 + |t|)^r)^A *
        (y^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ r t) y‖)) * (1 + |t| / T)^(r*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb q χ t y hy) (by positivity)

end DirichletWeylBound.GL2NaturalScaleDecay
