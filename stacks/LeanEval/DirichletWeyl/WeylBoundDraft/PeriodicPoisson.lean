module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PeriodicPoisson

open Complex MeasureTheory FourierTransform
open scoped SchwartzMap

noncomputable def dilation (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ ℝ) f

@[simp] theorem dilation_apply (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    dilation f c hc x = f (c*x) := by
  simp [dilation, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Fourier scaling in the convention with negative frequency in the integral. -/
theorem fourier_dilation (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (w : ℝ) :
    fourier (dilation f c hc.ne') w = (c : ℂ)⁻¹ * fourier f (w/c) := by
  simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq, dilation_apply]
  have he (x : ℝ) : -(x*w) = -((c*x)*(w/c)) := by field_simp
  simp_rw [he]
  rw [Measure.integral_comp_mul_left
    (fun x : ℝ => Real.fourierChar (-(x*(w/c))) • f x) c]
  rw [abs_of_pos (inv_pos.mpr hc)]
  simp only [Complex.real_smul, Complex.ofReal_inv]

/-- Poisson summation on a real translated lattice with arbitrary positive spacing. -/
theorem lattice_poisson (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∑' n : ℤ, f (a+c*n)) = (c : ℂ)⁻¹ *
      ∑' m : ℤ, fourier f ((m : ℝ)/c) *
        Complex.exp (2 * Real.pi * I * m * (a/c)) := by
  have h := (dilation f c hc.ne').tsum_eq_tsum_fourier (a/c)
  simp only [dilation_apply] at h
  have he (n : ℤ) : c*(a/c+(n : ℝ)) = a+c*n := by field_simp
  simp_rw [he, fourier_dilation f hc, fourier_coe_apply] at h
  simpa only [Complex.ofReal_one, Complex.ofReal_div, div_one, mul_assoc, tsum_mul_left] using h

/-- Schwartz decay gives absolute summability on the integer lattice. -/
theorem summable_int (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f (n : ℝ)) := by
  apply summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
  exact (f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite

theorem summable_fourier_scaled (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => fourier f ((m : ℝ)/c)) := by
  have hs := (summable_int (fourier (dilation f c hc.ne'))).mul_left (c : ℂ)
  refine (summable_congr (fun m => ?_)).mpr hs
  rw [fourier_dilation f hc]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp

theorem norm_phase (m : ℤ) (a c : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * m * (a/c))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem summable_fourier_phase (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun m : ℤ => fourier f ((m : ℝ)/c) *
      Complex.exp (2 * Real.pi * I * m * (a/c))) := by
  apply Summable.of_norm_bounded (summable_fourier_scaled f hc).norm
  intro m
  rw [norm_mul, norm_phase, mul_one]

/-- Finite-offset Poisson summation. In particular the offsets may be all residues modulo c. -/
theorem finite_poisson {ι : Type*} [Fintype ι] (f : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : 0 < c)
    (A : ι → ℂ) (a : ι → ℝ) :
    (∑ i, A i * ∑' n : ℤ, f (a i+c*n)) = (c : ℂ)⁻¹ *
      ∑' m : ℤ, fourier f ((m : ℝ)/c) *
        ∑ i, A i * Complex.exp (2 * Real.pi * I * m * (a i/c)) := by
  classical
  simp_rw [lattice_poisson f hc]
  calc
    _ = (c : ℂ)⁻¹ * ∑ i, ∑' m : ℤ, A i *
        (fourier f ((m : ℝ)/c) * Complex.exp (2 * Real.pi * I * m * (a i/c))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [tsum_mul_left]
      ring
    _ = (c : ℂ)⁻¹ * ∑' m : ℤ, ∑ i, A i *
        (fourier f ((m : ℝ)/c) * Complex.exp (2 * Real.pi * I * m * (a i/c))) := by
      congr 1
      exact (Summable.tsum_finsetSum (fun i _ =>
        (summable_fourier_phase f hc (a i)).mul_left (A i))).symm
    _ = _ := by
      congr 1
      apply tsum_congr
      intro m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end DirichletWeylBound.PeriodicPoisson

