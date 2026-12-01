module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SpatialComplementPower

/-- Two additional spatial integrations by parts give an integrable cosh envelope. -/
lemma envelope (N : ℕ){X C F : ℝ}(hX : 1≤X)(hC : 1≤C)(hF : X*C≤F) :
    (1/F)^(N+2)≤X^(-(N:ℝ))*C^(-3/2:ℝ) := by
  have hX0 : 0<X := by linarith
  have hC0 : 0<C := by linarith
  calc
    _ = F^(-((N+2:ℕ):ℝ)) := by simp only [Real.rpow_neg_natCast,one_div,inv_pow,zpow_neg,zpow_natCast]
    _ ≤ (X*C)^(-((N+2:ℕ):ℝ)) := Real.rpow_le_rpow_of_nonpos (mul_pos hX0 hC0) hF (by exact neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = X^(-((N+2:ℕ):ℝ))*C^(-((N+2:ℕ):ℝ)) := Real.mul_rpow hX0.le hC0.le
    _ ≤ _ := by
      apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hX (by push_cast;linarith))
        (Real.rpow_le_rpow_of_exponent_le hC (by push_cast;have := Nat.cast_nonneg (α:=ℝ) N;linarith)) <;> positivity

/-- The actual height lower bound converts spatial IBP into arbitrary T-saving. -/
lemma height (N : ℕ){T Δ X C B : ℝ}(hT : 1≤T)(hDT : Δ≤T)
    (hC : 0<C)(hX : T/C≤X)(hN : B+2≤(N:ℝ)) :
    Δ*T*X^(-(N:ℝ))≤C^N*T^(-B) := by
  have hT0 : 0<T := by linarith
  have hX0 : 0<T/C := div_pos hT0 hC
  have hXp : 0<X := hX0.trans_le hX
  have hp : X^(-(N:ℝ))≤(T/C)^(-(N:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hX0 hX (neg_nonpos.mpr (Nat.cast_nonneg _))
  have he : (T/C)^(-(N:ℝ))=C^N*T^(-(N:ℝ)) := by
    simp only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_pow,inv_div]
    ring
  rw [he] at hp
  calc
    _ ≤ T^2*(C^N*T^(-(N:ℝ))) := mul_le_mul (by nlinarith) hp (by positivity) (by positivity)
    _ = C^N*T^(2-(N:ℝ)) := by
      rw [Real.rpow_sub hT0,Real.rpow_two,Real.rpow_natCast,Real.rpow_neg_natCast,zpow_neg,zpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (pow_nonneg hC.le _)

end DirichletWeylBound.SpatialComplementPower
