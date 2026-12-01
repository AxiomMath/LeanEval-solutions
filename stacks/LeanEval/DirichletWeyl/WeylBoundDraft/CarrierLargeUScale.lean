module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierLargeUScale

/-- A finite number of integrations by parts supplies any requested saving once the true
large-U and width gains each have a fixed positive power saving. -/
lemma exists_order {ρ : ℝ} (hρ : 0<ρ) (A : ℝ) : ∃ n : ℕ, A≤ρ*(n:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (A/ρ)
  exact ⟨n,by have := (div_lt_iff₀ hρ).mp hn;nlinarith⟩

lemma gain_pow_le {T Δ X ρ A : ℝ} (hT : 1≤T) (hΔ : 0≤Δ) (hX : 0≤X)
    (hwidth : Δ/T≤T^(-ρ)) (hlarge : X/T^2≤T^(-ρ))
    (n : ℕ) (hn : A≤ρ*(n:ℝ)) :
    (Δ/T+X/T^2)^n≤2^n*T^(-A) := by
  have hT0 : 0<T := by linarith
  calc
    _ ≤ (2*T^(-ρ))^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = 2^n*T^((-ρ)*(n:ℝ)) := by rw [mul_pow,Real.rpow_mul hT0.le,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (by nlinarith)) (by positivity)

end DirichletWeylBound.CarrierLargeUScale
