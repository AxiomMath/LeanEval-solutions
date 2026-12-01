module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveTest
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactEulerInverse
open Set MeasureTheory CompactPositiveTest
open scoped ContDiff Topology

/-- A weighted compact primitive has zero fourth moment when its derivative has zero fifth moment. -/
theorem fourth_moment_zero {A : ℝ → ℝ} (hA : Good A)
    (hi : ∫ x, x^5 * deriv A x = 0) : ∫ x, x^4 * A x = 0 := by
  have hd : ContDiff ℝ ∞ (deriv A) := by simpa using hA.1.deriv'
  have hc : HasCompactSupport (deriv A) := hA.2.1.deriv
  have hi1 : Integrable (fun x : ℝ => x^5 * deriv A x) :=
    ((continuous_id.pow 5).mul hd.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi2 : Integrable (fun x : ℝ => (5*x^4) * A x) :=
    ((continuous_const.mul (continuous_id.pow 4)).mul hA.1.continuous).integrable_of_hasCompactSupport hA.2.1.mul_left
  have hi3 : Integrable (fun x : ℝ => x^5 * A x) :=
    ((continuous_id.pow 5).mul hA.1.continuous).integrable_of_hasCompactSupport hA.2.1.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x^5) (u' := fun x : ℝ => 5*x^4)
    (v := A) (v' := deriv A)
    (fun x _ => by simpa [Pi.pow_def] using (hasDerivAt_id x).pow 5)
    (fun x _ => (hA.1.differentiable (by simp) x).hasDerivAt) hi1 hi2 hi3
  have he : (∫ x, 5*x^4*A x) = 5 * ∫ x, x^4*A x := by
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  rw [hi,he] at h
  linarith

/-- Explicit second derivative of the compact inverse construction. -/
theorem deriv_div_sq {A B ζ : ℝ → ℝ} (hA : Good A) (hB : Good B)
    (hAd : ∀ x, deriv A x = ζ x / x^2) (hBd : ∀ x, deriv B x = x^4 * A x)
    (x : ℝ) (hx : x ≠ 0) :
    deriv (deriv (fun y => B y / y^2)) x - 6 * (B x / x^2) / x^2 = ζ x := by
  have hAa (y : ℝ) : HasDerivAt A (ζ y / y^2) y := by
    rw [← hAd y]
    exact (hA.1.differentiable (by simp) y).hasDerivAt
  have hBa (y : ℝ) : HasDerivAt B (y^4 * A y) y := by
    rw [← hBd y]
    exact (hB.1.differentiable (by simp) y).hasDerivAt
  have hd (y : ℝ) (hy : y ≠ 0) :
      deriv (fun z => B z / z^2) y = y^2*A y - 2*B y/y^3 := by
    have hh := ((hBa y).div ((hasDerivAt_id y).pow 2) (pow_ne_zero 2 hy)).deriv
    simp only [Pi.div_def, Pi.pow_def, id_eq] at hh
    rw [hh]
    field_simp
    ring
  have he : deriv (fun y => B y / y^2) =ᶠ[𝓝 x] (fun y => y^2*A y - 2*B y/y^3) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact hd y hy
  rw [he.deriv_eq]
  have hh := ((((hasDerivAt_id x).pow 2).mul (hAa x)).sub
    (((hBa x).const_mul 2).div ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx))).deriv
  simp only [Pi.sub_def, Pi.mul_def, Pi.div_def, Pi.pow_def, id_eq] at hh
  rw [hh]
  field_simp
  ring

/-- Compact solvability of the λ=6 Euler adjoint with exactly its two moment obstructions. -/
theorem exists_inverse {ζ : ℝ → ℝ} (hζ : Good ζ)
    (hneg : ∫ x, ζ x / x^2 = 0) (hpos : ∫ x, x^3*ζ x = 0) :
    ∃ η : ℝ → ℝ, Good η ∧ ∀ x, 0 < x →
      deriv (deriv η) x - 6 * η x / x^2 = ζ x := by
  obtain ⟨A,hA,hAd⟩ := exists_primitive (div_pow_good hζ 2) hneg
  have hiA : ∫ x, x^4*A x = 0 := fourth_moment_zero hA (by
    convert hpos using 1
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    rw [hAd x]
    field_simp)
  obtain ⟨B,hB,hBd⟩ := exists_primitive (pow_mul_good hA 4) hiA
  exact ⟨fun x => B x / x^2, div_pow_good hB 2,
    fun x hx => deriv_div_sq hA hB hAd hBd x (ne_of_gt hx)⟩

end DirichletWeylBound.CompactEulerInverse
