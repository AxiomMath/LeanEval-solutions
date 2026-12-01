module
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HyperbolicSeedDiagonal
open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The actual positive-height hyperbolic diagonal mass. -/
def mass (φ : ℝ→ℂ) : ℝ := ∫ y in Ioi (0:ℝ), ‖φ y‖^2/y^2

lemma mass_nonneg (φ : ℝ→ℂ) : 0≤mass φ := integral_nonneg (fun _ => by positivity)

lemma self_integral (φ : ℝ→ℂ) :
    (∫y in Ioi (0:ℝ),φ y*conj (φ y)/(y:ℂ)^2)=(mass φ:ℂ) := by
  unfold mass
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [Complex.mul_conj',ofReal_div,ofReal_pow]

lemma integrand_scale {n : ℝ} (hn : 0<n) (φ ψ : ℝ→ℂ) {y : ℝ} (hy : 0<y) :
    ((Real.sqrt n:ℂ)⁻¹*φ (n*y))*conj ((Real.sqrt n:ℂ)⁻¹*ψ (n*y))/(y:ℂ)^2 =
      (n:ℂ)*(φ (n*y)*conj (ψ (n*y))/(n*y:ℂ)^2) := by
  have hn0 : (n:ℂ)≠0 := ofReal_ne_zero.mpr hn.ne'
  have hy0 : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
  have hs0 : (Real.sqrt n:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  have hs : (Real.sqrt n:ℂ)^2=(n:ℂ) := by exact_mod_cast Real.sq_sqrt hn.le
  simp only [map_mul,map_inv₀,conj_ofReal]
  field_simp
  linear_combination -φ (n*y)*conj (ψ (n*y))*hs

/-- Positive scaling preserves the literal diagonal integral, including total integrals. -/
theorem integral_scale {n : ℝ} (hn : 0<n) (φ ψ : ℝ→ℂ) :
    (∫y in Ioi (0:ℝ),((Real.sqrt n:ℂ)⁻¹*φ (n*y))*
      conj ((Real.sqrt n:ℂ)⁻¹*ψ (n*y))/(y:ℂ)^2)=
      ∫y in Ioi (0:ℝ),φ y*conj (ψ y)/(y:ℂ)^2 := by
  have hn0 : (n:ℂ)≠0 := ofReal_ne_zero.mpr hn.ne'
  calc
    _ = ∫y in Ioi (0:ℝ),(n:ℂ)*(φ (n*y)*conj (ψ (n*y))/(n*y:ℂ)^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact integrand_scale hn φ ψ hy
    _ = _ := by
      rw [integral_const_mul]
      have h := integral_comp_mul_left_Ioi (fun y : ℝ => φ y*conj (ψ y)/(y:ℂ)^2) 0 hn
      simp only [ofReal_mul,mul_zero] at h
      rw [h,Complex.real_smul]
      push_cast
      rw [←mul_assoc,mul_inv_cancel₀ hn0,one_mul]

end DirichletWeylBound.HyperbolicSeedDiagonal
