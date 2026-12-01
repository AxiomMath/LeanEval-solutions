module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryParameters
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.NonoscillatoryRange
open Real

/-- Individual normalized frequency bounds control the actual derivative height. -/
theorem height_le {Q T X η : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (hX : X ≤ T^2*Q^η) {μ : Fin 3 → ℝ} (hμ : ∀ i, |μ i| ≤ Q^η) :
    1+T+X+(∑ i, |μ i|) ≤ 6*T^2*Q^η := by
  have hpow : 1 ≤ Q^η := Real.one_le_rpow hQ hη
  have hT2 : T ≤ T^2 := by nlinarith
  have hscale : T^2 ≤ T^2*Q^η := le_mul_of_one_le_right (sq_nonneg T) hpow
  have hsum : ∑ i : Fin 3, |μ i| ≤ 3*Q^η := by
    calc
      _ ≤ ∑ i : Fin 3, Q^η := Finset.sum_le_sum (fun i _ => hμ i)
      _ = _ := by simp
  have hfreq : Q^η ≤ T^2*Q^η := le_mul_of_one_le_left (by positivity) (by nlinarith)
  nlinarith

/-- Product-frequency constraint with no loss from taking a rectangular box. -/
theorem product_frequency_le {Q η : ℝ} (hQ : 0 < Q) {μ : Fin 3 → ℝ}
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ : ∀ i, μ i ≤ Q^η) :
    (∏ i, μ i) ≤ Q^(3*η) := by
  calc
    _ ≤ ∏ _i : Fin 3, Q^η := Finset.prod_le_prod₀ (fun i _ => hμ0 i) (fun i _ => hμ i)
    _ = Q^(3*η) := by simp only [Fin.prod_univ_three]; rw [← Real.rpow_add hQ,← Real.rpow_add hQ]; congr 1; ring

/-- Polynomial physical scale bound, with a fixed exponent before epsilon is chosen. -/
theorem scale_product_le {Q C K η : ℝ} (hQ : 2 ≤ Q) (hC : 0 < C) (hK : 0 ≤ K)
    (hη : η ≤ 1) (hCQ : C ≤ Q^K) {M : Fin 3 → ℝ} (hM0 : ∀ i, 0 ≤ M i)
    (hM : ∀ i, M i ≤ C*Q^η) :
    (C*(∏ i, M i))*(1+(∏ i, M i)/C) ≤ Q^(6*K+7) := by
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hMp : 0 ≤ ∏ i, M i := Finset.prod_nonneg (fun i _ => hM0 i)
  have hmul : ∏ i, M i ≤ (C*Q^η)^3 := by
    calc
      _ ≤ ∏ _i : Fin 3, C*Q^η := Finset.prod_le_prod₀ (fun i _ => hM0 i) (fun i _ => hM i)
      _ = _ := by simp
  have hQη : Q^η ≤ Q := by simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hη
  have hS : C*(∏ i, M i) ≤ Q^(4*K+3) := by
    calc
      _ ≤ C*(C*Q^η)^3 := mul_le_mul_of_nonneg_left hmul hC.le
      _ ≤ Q^K*(Q^K*Q)^3 := by gcongr
      _ = Q^(4*K+3) := by
        rw [mul_pow,← Real.rpow_mul_natCast hQ0.le,← Real.rpow_natCast Q 3,← Real.rpow_add hQ0,← Real.rpow_add hQ0]
        congr 1
        ring
  have hP : (∏ i, M i)/C ≤ Q^(2*K+3) := by
    calc
      _ ≤ (C*Q^η)^3/C := div_le_div_of_nonneg_right hmul hC.le
      _ = C^2*(Q^η)^3 := by field_simp
      _ ≤ (Q^K)^2*Q^3 := by gcongr
      _ = Q^(2*K+3) := by
        rw [← Real.rpow_mul_natCast hQ0.le,← Real.rpow_natCast Q 3,← Real.rpow_add hQ0]
        congr 1
        ring
  have hsum : Q^(4*K+3) ≤ Q^(6*K+6) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  calc
    _ ≤ Q^(4*K+3)*(1+Q^(2*K+3)) := mul_le_mul hS (add_le_add le_rfl hP) (by positivity) (by positivity)
    _ = Q^(4*K+3)+Q^(6*K+6) := by
      rw [mul_add,mul_one,← Real.rpow_add hQ0]
      congr 2
      ring
    _ ≤ 2*Q^(6*K+6) := by linarith
    _ ≤ Q*Q^(6*K+6) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = Q^(6*K+7) := by rw [show (6*K+7:ℝ)=1+(6*K+6) by ring,Real.rpow_add hQ0 1 (6*K+6),Real.rpow_one]

end DirichletWeylBound.NonoscillatoryRange
