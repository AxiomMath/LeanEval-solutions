module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DivisorBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroModulusLoss

/-- Fixed fractions of the requested loss absorb the exact fourth power of the
scale enlargement and the square of the divisor count. -/
theorem exists_bound {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ q : ℕ, 0 < q →
      ((q:ℝ)^(ε/16))^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε/8+ε/8) ≤ K*(q:ℝ)^ε := by
  obtain ⟨C,hC,hbound⟩ := DivisorBound.exists_divisor_subpower (ε/4) (by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro q hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ ((q:ℝ)^(ε/16))^4*(C*(q:ℝ)^(ε/4))^2*(q:ℝ)^(ε/8+ε/8) := by
      gcongr
      exact hbound q hq
    _ = C^2*(q:ℝ)^ε := by
      rw [mul_pow,← Real.rpow_mul_natCast hq0.le,← Real.rpow_mul_natCast hq0.le]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = C^2*((q:ℝ)^(ε/16*4)*(q:ℝ)^(ε/4*2)*(q:ℝ)^(ε/8+ε/8)) := by ring
        _ = _ := by rw [← Real.rpow_add hq0,← Real.rpow_add hq0]; congr 2; ring

end DirichletWeylBound.ZeroModulusLoss
