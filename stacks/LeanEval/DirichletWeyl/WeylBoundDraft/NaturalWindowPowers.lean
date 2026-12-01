module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.NaturalWindowPowers

lemma exists_order {η : ℝ} (hη : 0<η) (a : ℕ) (B : ℝ) : ∃A : ℕ,(a:ℝ)+B≤η*A := by
  obtain ⟨A,hA⟩ := exists_nat_ge (((a:ℝ)+B)/η)
  exact ⟨A,(div_le_iff₀ hη).mp hA |>.trans_eq (by ring)⟩

lemma saving {Q η B : ℝ} {a A : ℕ} (hQ : 1≤Q) (hA : (a:ℝ)+B≤η*A) :
    Q^a/(Q^η/4)^A≤4^A*Q^(-B) := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have he : (Q^η)^A=Q^(η*(A:ℝ)) := by rw [← Real.rpow_natCast (Q^η) A,← Real.rpow_mul hQ0.le]
  calc
    _ = 4^A*(Q^(a:ℝ)/Q^(η*(A:ℝ))) := by rw [Real.rpow_natCast,div_pow,he];field_simp
    _ = 4^A*Q^((a:ℝ)-η*A) := by rw [← Real.rpow_sub hQ0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) (by positivity)

end DirichletWeylBound.NaturalWindowPowers
