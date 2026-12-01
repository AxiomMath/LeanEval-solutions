module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyRange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PhysicalRangeThreshold
open Real

/-- Constants from the actual windows are absorbed above a conductor threshold chosen first. -/
theorem exists_parameters {η : ℝ} (hη : 0<η) :
    ∃ κ Q₀ : ℝ, 0<κ ∧ 3*κ≤η ∧ 1≤Q₀ ∧ ∀ Q : ℝ,Q₀≤Q → 2≤Q^κ := by
  let κ := η/3
  let Q₀ := (2:ℝ)^(1/κ)
  have hκ : 0<κ := by dsimp [κ];positivity
  have hQ₀ : 1≤Q₀ := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨κ,Q₀,hκ,by dsimp [κ];linarith,hQ₀,?_⟩
  intro Q hQ
  have hh := Real.rpow_le_rpow (by positivity : 0≤Q₀) hQ hκ.le
  have he : Q₀^κ=2 := by
    dsimp [Q₀]
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    field_simp
    norm_num
  rwa [he] at hh

/-- Factor two from the true window costs one additional small conductor exponent. -/
theorem factor_two {Q a κ : ℝ} (hQ : 0<Q) (ha : 0≤a) (hp : 2≤Q^κ) :
    2*a*Q^κ≤a*Q^(2*κ) := by
  rw [show 2*κ=κ+κ by ring,Real.rpow_add hQ]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha) (by positivity : 0≤Q^κ)
  nlinarith

/-- The plus low-center/low-frequency range meets the actual height-dependent residual range. -/
theorem plus_range {Q T X μ κ η : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hκ : 0≤κ)
    (hκη : 3*κ≤η) (hp : 2≤Q^κ) (hX : X≤2*T^2*Q^κ)
    (hμ : μ≤8*(T+X)*Q^κ) : X≤T^2*Q^η ∧ μ≤16*T^2*Q^η := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hx : X≤T^2*Q^(2*κ) := hX.trans (factor_two hQ0 (sq_nonneg _) hp)
  have he : Q^(2*κ)≤Q^η := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  refine ⟨hx.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)),?_⟩
  calc
    _ ≤ 8*(T+X)*Q^κ := hμ
    _ ≤ 16*T^2*Q^(2*κ+κ) := HeightFrequencyRange.natural_frequency_le hQ hT (by positivity) hx
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) (by positivity)

/-- The minus natural scale T(1+X) also gives quadratic height after its linear-X tail is removed. -/
theorem minus_range {Q T X μ κ η : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hκ : 0≤κ)
    (hκη : 3*κ≤η) (hp : 2≤Q^κ) (hX : X≤2*T*Q^κ)
    (hμ : μ≤8*T*(1+X)*Q^κ) : X≤T^2*Q^η ∧ μ≤16*T^2*Q^η := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  have hx : X≤T*Q^(2*κ) := hX.trans (factor_two hQ0 (by linarith) hp)
  have ht2 : T≤T^2 := by nlinarith
  have he : Q^(2*κ)≤Q^η := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have ht : 1≤T*Q^(2*κ) := one_le_mul_of_one_le_of_one_le hT (Real.one_le_rpow hQ (by positivity))
  refine ⟨hx.trans (mul_le_mul ht2 he (by positivity) (sq_nonneg _)),?_⟩
  calc
    _ ≤ 8*T*(1+X)*Q^κ := hμ
    _ ≤ 8*T*(T*Q^(2*κ)+T*Q^(2*κ))*Q^κ := by gcongr
    _ = 16*T^2*Q^(3*κ) := by rw [show 3*κ=2*κ+κ by ring,Real.rpow_add hQ0];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hκη) (by positivity)

end DirichletWeylBound.PhysicalRangeThreshold
