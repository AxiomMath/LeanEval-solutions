module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open MeasureTheory
namespace DirichletWeylBound.SinhResonanceKernel

def kernel (u : ℝ) : ℝ := (1+|u|)^(-3/2:ℝ)

lemma nonneg (u : ℝ) : 0≤kernel u := by unfold kernel;positivity

lemma abs_le_abs_sinh (v : ℝ) : |v|≤|Real.sinh v| := by
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.mpr (abs_nonneg v)

lemma integrable : Integrable kernel := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume)
    (by norm_num : (Module.finrank ℝ ℝ : ℝ)<(3/2:ℝ))
  change Integrable (fun u : ℝ => (1+|u|)^(-3/2:ℝ))
  simpa only [Real.norm_eq_abs,neg_div] using h

lemma integrable_scaled {X : ℝ} (hX : 0<X) : Integrable (fun v => kernel (X*v)) :=
  integrable.comp_mul_left' hX.ne'

lemma integral_scaled {X : ℝ} (hX : 0<X) :
    (∫ v : ℝ, kernel (X*v))=(∫ v : ℝ, kernel v)/X := by
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hX),smul_eq_mul]
  ring

lemma small {z : ℝ} (hz : 0≤z) (hz' : z≤1) : 1≤4*kernel z := by
  have hbase : 1≤1+z := by linarith
  have h : (1/4:ℝ)≤(1+z)^(-3/2:ℝ) := by
    calc
      _ = (2:ℝ)^(-2:ℝ) := by norm_num
      _ ≤ (1+z)^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  simpa only [kernel,abs_of_nonneg hz] using (by linarith : 1≤4*(1+z)^(-3/2:ℝ))

lemma large {z : ℝ} (hz : 1≤z) : z^(-3/2:ℝ)≤4*kernel z := by
  have hz0 : 0<z := by linarith
  have ht : (1/4:ℝ)≤(2:ℝ)^(-3/2:ℝ) := by
    calc
      _ = (2:ℝ)^(-2:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h : (1/4:ℝ)*z^(-3/2:ℝ)≤(1+z)^(-3/2:ℝ) := by
    calc
      _ ≤ (2:ℝ)^(-3/2:ℝ)*z^(-3/2:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (2*z)^(-3/2:ℝ) := (Real.mul_rpow (by norm_num) hz0.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  simpa only [kernel,abs_of_pos hz0] using (by linarith : z^(-3/2:ℝ)≤4*(1+z)^(-3/2:ℝ))

end DirichletWeylBound.SinhResonanceKernel
