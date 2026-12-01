module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BandTailSquareRoot

/-- A low-frequency inverse-scale estimate and a global square-root frequency estimate combine
into a uniform square-root scale bound. -/
theorem bound {E : Type*}[NormedAddCommGroup E]{f : ℝ→E}{c P B C₁ C₂ : ℝ}
    (hc : 0<c)(hP : 1≤P)(hB : 0≤B)(hC₁ : 0≤C₁)(hC₂ : 0≤C₂)
    (hhigh : ∀y,‖f y‖≤C₁*B/Real.sqrt (1+|y|))
    (hlow : ∀y,|y|≤c*P → ‖f y‖≤C₂*B/(1+P+|y|))(y : ℝ) :
    ‖f y‖≤(C₁/Real.sqrt c+C₂)*B/Real.sqrt P := by
  have hP0 : 0<P := lt_of_lt_of_le zero_lt_one hP
  have hsP : 0<Real.sqrt P := Real.sqrt_pos.mpr hP0
  by_cases hy : |y|≤c*P
  · have hsq : Real.sqrt P≤1+P+|y| := by
      have hh := Real.sqrt_le_self_iff.mpr (Or.inr hP)
      linarith only [hh,abs_nonneg y]
    calc
      _ ≤ C₂*B/(1+P+|y|) := hlow y hy
      _ ≤ C₂*B/Real.sqrt P := div_le_div_of_nonneg_left (by positivity) hsP hsq
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hsP.le
        apply mul_le_mul_of_nonneg_right _ hB
        exact le_add_of_nonneg_left (div_nonneg hC₁ (Real.sqrt_nonneg c))
  · have hh : c*P≤1+|y| := by linarith only [lt_of_not_ge hy]
    have hsqrt : Real.sqrt c*Real.sqrt P≤Real.sqrt (1+|y|) := by
      rw [←Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt hh
    calc
      _ ≤ C₁*B/Real.sqrt (1+|y|) := hhigh y
      _ ≤ C₁*B/(Real.sqrt c*Real.sqrt P) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt
      _ = (C₁/Real.sqrt c)*B/Real.sqrt P := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hsP.le
        apply mul_le_mul_of_nonneg_right _ hB
        exact le_add_of_nonneg_right hC₂

end DirichletWeylBound.BandTailSquareRoot
