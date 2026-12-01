module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactHorizontalIntegral
open Complex MeasureTheory
open scoped ComplexConjugate

/-- A literal compact horizontal integral varies continuously with the remaining parameter. -/
theorem continuous_conj_mean {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ x in (0:ℝ)..1, conj (f (x,r))) := by
  have hc : Continuous (fun p : ℝ × ℝ => conj (f (p.2,p.1))) :=
    Complex.continuous_conj.comp (hf.comp continuous_swap)
  have h := continuous_parametric_integral_of_continuous
    (μ:=(volume : Measure ℝ)) (f:=fun r x : ℝ => conj (f (x,r))) hc (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1))
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1),
    integral_Icc_eq_integral_Ioc] using h

end DirichletWeylBound.CompactHorizontalIntegral
