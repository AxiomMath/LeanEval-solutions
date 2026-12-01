module
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ENatToNat
import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveSquareSubstitution
open Complex MeasureTheory Set

lemma image {a : ℝ} (ha : 0<a) : (fun x : ℝ => a*x^2) '' Ioi 0=Ioi 0 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mul_pos ha (sq_pos_of_pos hx)
  · intro hz
    refine ⟨Real.sqrt (z/a),Real.sqrt_pos.mpr (div_pos hz ha),?_⟩
    dsimp only
    rw [Real.sq_sqrt (div_pos hz ha).le]
    field_simp

lemma injective {a : ℝ} (ha : 0<a) : InjOn (fun x : ℝ => a*x^2) (Ioi 0) := by
  intro x hx y hy h
  have hh := mul_left_cancel₀ ha.ne' h
  have hx0 : 0<x := hx
  have hy0 : 0<y := hy
  nlinarith

lemma derivative (a x : ℝ) : HasDerivAt (fun x : ℝ => a*x^2) (2*a*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul a using 1 <;>
    first | rfl | (norm_num <;> ring)

lemma density {a x : ℝ} (ha : 0<a) (hx : 0<x) (z : ℂ) :
    |2*a*x| • (z/((a*x^2:ℝ):ℂ))=2*(z/(x:ℂ)) := by
  rw [abs_of_pos (by positivity),Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne',Complex.ofReal_ne_zero.mpr hx.ne']

/-- The actual logarithmic measure transforms by d(a*x²)/(a*x²)=2 dx/x. -/
theorem integrable_iff {a : ℝ} (ha : 0<a) (f : ℝ → ℂ) :
    IntegrableOn (fun x : ℝ => f (a*x^2)/(x:ℂ)) (Ioi 0) ↔
      IntegrableOn (fun z : ℝ => f z/(z:ℂ)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x (_hx : x∈Ioi (0:ℝ)) => (derivative a x).hasDerivWithinAt) (injective ha)
    (fun z : ℝ => f z/(z:ℂ))
  rw [image ha] at h
  have he : (fun x : ℝ => |2*a*x| • (f (a*x^2)/((a*x^2:ℝ):ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ => 2*(f (a*x^2)/(x:ℂ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact density ha hx _
  simp only [IntegrableOn] at h ⊢
  rw [integrable_congr he] at h
  exact ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ)≠0)) _).symm.trans h.symm)

/-- Exact square substitution with positive scaling for the ordinary complex Bochner integral. -/
theorem integral {a : ℝ} (ha : 0<a) (f : ℝ → ℂ) :
    (∫x : ℝ in Ioi 0, f (a*x^2)/(x:ℂ))=
      (1/2:ℂ)*∫z : ℝ in Ioi 0, f z/(z:ℂ) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (_hx : x∈Ioi (0:ℝ)) => (derivative a x).hasDerivWithinAt) (injective ha)
    (fun z : ℝ => f z/(z:ℂ))
  rw [image ha] at h
  have he : (∫x : ℝ in Ioi 0, |2*a*x| • (f (a*x^2)/((a*x^2:ℝ):ℂ)))=
      2*(∫x : ℝ in Ioi 0, f (a*x^2)/(x:ℂ)) := by
    rw [←integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => density ha hx _)
  rw [he] at h
  linear_combination -h/2

/-- Exact transport of the integral norm, used to justify product-space Fubini after substitution. -/
theorem integral_norm {a : ℝ} (ha : 0<a) (f : ℝ → ℂ) :
    (∫x : ℝ in Ioi 0, ‖f (a*x^2)/(x:ℂ)‖)=
      (1/2:ℝ)*∫z : ℝ in Ioi 0, ‖f z/(z:ℂ)‖ := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (_hx : x∈Ioi (0:ℝ)) => (derivative a x).hasDerivWithinAt) (injective ha)
    (fun z : ℝ => ‖f z/(z:ℂ)‖)
  rw [image ha] at h
  have he : (∫x : ℝ in Ioi 0, |2*a*x| • ‖f (a*x^2)/((a*x^2:ℝ):ℂ)‖)=
      2*(∫x : ℝ in Ioi 0, ‖f (a*x^2)/(x:ℂ)‖) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hh := congrArg norm (density ha hx (f (a*x^2)))
    simpa only [norm_smul,Real.norm_eq_abs,abs_abs,norm_mul,norm_ofNat,smul_eq_mul] using hh
  rw [he] at h
  linarith

end DirichletWeylBound.PositiveSquareSubstitution
