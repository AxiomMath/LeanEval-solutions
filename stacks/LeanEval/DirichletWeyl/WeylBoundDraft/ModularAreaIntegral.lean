module
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ModularAreaIntegral
open Real MeasureTheory Set

lemma one_sub_sq_pos {x : ℝ} (hx : x∈Icc (-1/2:ℝ) (1/2)) : 0<1-x^2 := by
  have h : 0<(x+1)*(1-x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
  nlinarith

lemma integral_inverse_square {a : ℝ} (ha : 0<a) :
    (∫ y : ℝ in Ioi a, (1/y)^2)=1/a := by
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ha
  have heq : ∀ y∈Ioi a, (1/y)^2=y^(-2:ℝ) := by
    intro y hy
    rw [Real.rpow_neg (ha.trans hy).le,Real.rpow_two]
    simp [one_div,inv_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,h]
  norm_num [Real.rpow_neg_one]

lemma continuousOn_inverse_sqrt : ContinuousOn (fun x : ℝ => 1/Real.sqrt (1-x^2)) (Icc (-1/2:ℝ) (1/2)) :=
  continuousOn_const.div (by fun_prop) (fun x hx => (Real.sqrt_pos.mpr (one_sub_sq_pos hx)).ne')

/-- The literal elementary hyperbolic area integral of the original modular open domain. -/
theorem area_integral : (∫ x : ℝ in Ioo (-1/2:ℝ) (1/2), 1/Real.sqrt (1-x^2))=Real.pi/3 := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ)≤1/2)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => Real.hasDerivAt_arcsin (by rw [uIcc_of_le (by norm_num)] at hx; linarith [hx.1])
      (by rw [uIcc_of_le (by norm_num)] at hx; linarith [hx.2]))
    (ContinuousOn.intervalIntegrable (by
      simpa only [uIcc_of_le (by norm_num : (-1/2:ℝ)≤1/2)] using continuousOn_inverse_sqrt))]
  have h : Real.arcsin (1/2)=Real.pi/6 := by
    rw [←Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [show (-1/2:ℝ)=-(1/2:ℝ) by ring,Real.arcsin_neg,h]
  ring

end DirichletWeylBound.ModularAreaIntegral
