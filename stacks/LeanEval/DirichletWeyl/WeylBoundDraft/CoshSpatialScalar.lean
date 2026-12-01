module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Complex
namespace DirichletWeylBound.CoshSpatialScalar

lemma sqrt_cancellation {c h : ℝ} (hc : 0<c) (hh : 0<h) :
    c^(3/2 : ℝ)*Real.sqrt (2*h)*Real.sqrt (2*Real.pi/(4*Real.pi*h/c))=c^2 := by
  have hr : 2*Real.pi/(4*Real.pi*h/c)=c/(2*h) := by field_simp [hc.ne',hh.ne',Real.pi_ne_zero];ring
  rw [hr,Real.sqrt_div hc.le]
  have hs : Real.sqrt (2*h)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    _ = c^(3/2 : ℝ)*Real.sqrt c := by field_simp
    _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_add hc];norm_num

lemma phase_cancellation (s : ℝ) :
    Complex.exp (Complex.I*((s*Real.pi/4 : ℝ) : ℂ))*Complex.exp (-Complex.I*s*Real.pi/4)=1 := by
  rw [← Complex.exp_add]
  have he : Complex.I*((s*Real.pi/4 : ℝ) : ℂ)+ -Complex.I*s*Real.pi/4=0 := by push_cast;ring
  rw [he,Complex.exp_zero]

lemma remainder_factor {H X : ℝ} (hH : 0<H) (hX : 0<X) (T : ℝ) :
    H^2*(T^2/(H*Real.sqrt X))*X^(-5/2 : ℝ)=H*T^2*X^(-3 : ℝ) := by
  have he : Real.sqrt X*X^(-3 : ℝ)=X^(-5/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hX]
    norm_num
  rw [← he]
  field_simp [hH.ne',(Real.sqrt_pos.mpr hX).ne']

end DirichletWeylBound.CoshSpatialScalar
