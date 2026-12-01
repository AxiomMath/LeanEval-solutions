module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPhase
public import Mathlib.Analysis.Fourier.AddCircle

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UnitIntervalFourier
open Complex MeasureTheory CuspFourierPhase
open scoped ENNReal

/-- The genuine negative-phase unit-interval coefficient. -/
@[expose] def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in Set.Ico (0:ℝ) 1, phase (-n) x * f x

/-- Mathlib's actual circle monomial uses the same positive-phase convention. -/
theorem phase_eq_fourier (n : ℤ) (x : ℝ) : phase n x = fourier n (x : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply]
  simp only [phase,frequency,Complex.ofReal_one,div_one]

/-- Exact interval/AddCircle coefficient identification, valid for every function. -/
theorem coeff_eq_fourierCoeffOn (f : ℝ → ℂ) (n : ℤ) :
    coeff f n = fourierCoeffOn (show (0:ℝ)<1 by norm_num) f n := by
  rw [fourierCoeffOn_eq_integral]
  norm_num only [sub_zero,div_one,one_smul]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),coeff,integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [phase,frequency,fourier_coe_apply,smul_eq_mul,sub_zero,
    Complex.ofReal_one,div_one]

/-- Parseval for the literal unit-interval coefficients, without periodicity or smoothness assumptions. -/
theorem parseval {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) :
    HasSum (fun n : ℤ => ‖coeff f n‖^2) (∫ x in Set.Ico (0:ℝ) 1, ‖f x‖^2) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hf
  have h := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) hf
  simpa only [← coeff_eq_fourierCoeffOn,sub_zero,inv_one,one_smul,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ico_eq_integral_Ioc] using h

end DirichletWeylBound.UnitIntervalFourier
