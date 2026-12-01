module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SpectralRemainderPowers
open Real

/-- The natural spectral expansion order is chosen before the conductor and height. -/
theorem exists_order {κ B : ℝ} (hκ : 0<κ) : ∃ N : ℕ, B≤κ*(N:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (B/κ)
  refine ⟨N,?_⟩
  have := (div_lt_iff₀ hκ).mp hN
  linarith

/-- Large oscillation compared to T² absorbs every order-dependent height loss. -/
theorem ratio_bound {Q T x κ : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hκ : 0≤κ)
    (hx : T^2*Q^κ≤x) : 1≤x ∧ T^2/x≤(Q^κ)⁻¹ := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hP : 1≤Q^κ := Real.one_le_rpow hQ hκ
  have hT2 : 1≤T^2 := one_le_pow₀ hT
  have hx1 : 1≤x := (one_le_mul_of_one_le_of_one_le hT2 hP).trans hx
  refine ⟨hx1,?_⟩
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (zero_lt_one.trans_le hx1) (Real.rpow_pos_of_pos hQ0 _)).mpr
  simpa using hx

/-- The localized spectral error retains a fixed height exponent four, independent of N. -/
theorem stationary_bound (N : ℕ) {Q T x κ : ℝ} (hQ : 1≤Q) (hT : 1≤T)
    (hκ : 0≤κ) (hx : T^2*Q^κ≤x) :
    T^(2*N+4)*x^(-1/2-(N:ℝ))≤T^4*Q^(-κ*(N:ℝ)) := by
  obtain ⟨hx1,hr⟩ := ratio_bound hQ hT hκ hx
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  calc
    _ ≤ T^(2*N+4)*x^(-(N:ℝ)) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      positivity
    _ = T^4*(T^2/x)^N := by
      rw [Real.rpow_neg hx0.le,Real.rpow_natCast,div_pow,pow_add,pow_mul]
      ring
    _ ≤ T^4*((Q^κ)⁻¹)^N := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_neg (by positivity : 0≤Q),← Real.rpow_mul_natCast hQ0.le]

/-- The separate nonstationary spectral tail also has a height exponent independent of its order. -/
theorem tail_bound (N : ℕ) {Q T x κ : ℝ} (hQ : 1≤Q) (hT : 1≤T)
    (hκ : 0≤κ) (hx : T^2*Q^κ≤x) :
    T^(N+2)*x^(-(N:ℝ))≤T^4*Q^(-κ*(N:ℝ)) := by
  obtain ⟨hx1,hr⟩ := ratio_bound hQ hT hκ hx
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hT0 : 0≤T := zero_le_one.trans hT
  have hT2 : T≤T^2 := by nlinarith
  have hT4 : T^2≤T^4 := pow_le_pow_right₀ hT (by omega)
  calc
    _ = T^2*(T/x)^N := by
      rw [Real.rpow_neg hx0.le,Real.rpow_natCast,div_pow,pow_add]
      ring
    _ ≤ T^4*((Q^κ)⁻¹)^N := by
      apply mul_le_mul hT4 ?_ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hT2 hx0.le).trans hr) _
    _ = _ := by
      rw [← Real.rpow_neg hQ0.le,← Real.rpow_mul_natCast hQ0.le]

/-- Arbitrary conductor saving after choosing the spectral order, with the same fixed T⁴. -/
theorem saving {Q κ B : ℝ} {N : ℕ} (hQ : 1≤Q) (hN : B≤κ*(N:ℝ)) :
    Q^(-κ*(N:ℝ))≤Q^(-B) :=
  Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

end DirichletWeylBound.SpectralRemainderPowers
