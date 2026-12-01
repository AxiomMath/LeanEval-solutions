module

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicMomentWeight
import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialMomentWeight

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScaledMomentEnvelope
open MeasureTheory Set Real

/-- A genuine smooth spectral envelope with scale R has the sharp cumulative
moment size R^(d-alpha); its tails are integrated, not set to zero. -/
theorem exists_envelope_bound (d α : ℝ) (hα : 0 ≤ α) (hαd : α < d) (hβ2 : d-α ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, f t) ≤ A*T^d) →
      ∀ R : ℝ, 1 ≤ R →
      Integrable (fun t : ℝ => (f t/(1+|t|)^α)/(1+|t|/R)^4) ∧
      (∫ t : ℝ, (f t/(1+|t|)^α)/(1+|t|/R)^4) ≤ C*A*R^(d-α) := by
  obtain ⟨K,hK,htrunc⟩ := DyadicMomentWeight.exists_truncated_bound d α hα hαd
  obtain ⟨D,hD,hweight⟩ := PolynomialMomentWeight.exists_weighted_bound
  refine ⟨D*K,mul_pos hD hK,?_⟩
  intro f hf hf0 A hA hb R hR
  have hR0 : 0 < R := by linarith
  let β := d-α
  let w : ℝ → ℝ := fun t => f t/(1+|t|)^α
  have hw : Continuous w := DyadicMomentWeight.continuous_weighted hf α
  have hw0 : ∀ t, 0 ≤ w t := fun t => div_nonneg (hf0 t) (Real.rpow_nonneg (by positivity) _)
  have hlocal (T : ℝ) (hT : 1 ≤ T) :
      (∫ u in -T..T, w (R*u)) ≤ (K*A*R^β/R)*(T+0)^β := by
    rw [intervalIntegral.integral_comp_mul_left w hR0.ne',smul_eq_mul,mul_neg,add_zero]
    have ht := htrunc f hf hf0 A hA hb (R*T) (by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hT)])
    calc
      _ ≤ R⁻¹*(K*A*(R*T)^β) := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hR0.le)
      _ = _ := by rw [Real.mul_rpow hR0.le (by linarith : 0 ≤ T)]; ring
  obtain ⟨hi,hbnd⟩ := hweight (fun u => w (R*u)) (hw.comp (by fun_prop))
    (fun u => hw0 _) (K*A*R^β/R) 0 β (by positivity) le_rfl
    (by dsimp [β]; linarith) hβ2 hlocal
  let F : ℝ → ℝ := fun t => w t/(1+|t|/R)^4
  have he : (fun u : ℝ => F (R*u)) = fun u => w (R*u)/(1+|u|)^4 := by
    funext u
    dsimp only [F]
    rw [abs_mul,abs_of_pos hR0,mul_div_cancel_left₀ _ hR0.ne']
  have hFi : Integrable F := (integrable_comp_mul_left_iff F hR0.ne').mp (by simpa only [he] using hi)
  refine ⟨hFi,?_⟩
  have hint := Measure.integral_comp_mul_left F R
  rw [he,abs_of_pos (inv_pos.mpr hR0),smul_eq_mul] at hint
  have hb' : (∫ u : ℝ, F (R*u)) ≤ D*(K*A*R^β/R) := by simpa only [he,add_zero,Real.one_rpow,mul_one] using hbnd
  rw [he,hint] at hb'
  have hx := mul_le_mul_of_nonneg_left hb' hR0.le
  calc
    (∫ t : ℝ, F t) = R*(R⁻¹*(∫ t : ℝ, F t)) := by field_simp
    _ ≤ R*(D*(K*A*R^β/R)) := hx
    _ = _ := by dsimp only [β]; field_simp

end DirichletWeylBound.ScaledMomentEnvelope
