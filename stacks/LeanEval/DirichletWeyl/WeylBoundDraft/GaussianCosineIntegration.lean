module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.ReduceModChar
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

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianCosineIntegration
open Complex MeasureTheory Set

lemma real_exponential (p k x : ℝ) :
    (GaussianMellin.exponential p k (GaussianMellin.line 0 x)).re=
      Real.exp (-p*x^2)*Real.cos (k*x) := by
  rw [GaussianMellin.exponential,GaussianMellin.quadratic,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im,pow_two]

lemma integrable_cosine {p : ℝ} (hp : 0<p) (k : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-p*x^2)*Real.cos (k*x)) := by
  have h := (GaussianMellin.integrable_exponential hp 0 k).re
  change Integrable (fun x : ℝ => (GaussianMellin.exponential p k (GaussianMellin.line 0 x)).re) at h
  simpa only [real_exponential] using h

lemma integral_cosine {p : ℝ} (hp : 0<p) (k : ℝ) :
    (∫x : ℝ, Real.exp (-p*x^2)*Real.cos (k*x))=
      Real.sqrt (Real.pi/p)*Real.exp (-k^2/(4*p)) := by
  have h := congrArg Complex.re (GaussianMellin.integral_exponential hp 0 k)
  have hi := integral_re (GaussianMellin.integrable_exponential hp 0 k)
  change (∫ x : ℝ, (GaussianMellin.exponential p k (GaussianMellin.line 0 x)).re)=
    (∫ x : ℝ, GaussianMellin.exponential p k (GaussianMellin.line 0 x)).re at hi
  rw [←hi] at h
  simpa only [real_exponential,Complex.ofReal_re] using h

/-- The elementary Gaussian cosine integral on the positive half-axis. -/
theorem integral_cosine_Ioi {p : ℝ} (hp : 0<p) (k : ℝ) :
    (∫x : ℝ in Ioi 0, Real.exp (-p*x^2)*Real.cos (k*x))=
      (Real.sqrt (Real.pi/p)/2)*Real.exp (-k^2/(4*p)) := by
  let f : ℝ → ℝ := fun x => Real.exp (-p*x^2)*Real.cos (k*x)
  have hn := integral_comp_neg_Ioi 0 f
  have he (x : ℝ) : f (-x)=f x := by simp [f]
  simp only [neg_zero,he] at hn
  have hs := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi (integrable_cosine hp k)
  change (∫x in Ioi 0, f x)+(∫x in (Ioi 0)ᶜ, f x)=∫x : ℝ, f x at hs
  rw [compl_Ioi,←hn] at hs
  have hf := integral_cosine hp k
  change (∫x : ℝ, f x)=_ at hf
  rw [hf] at hs
  change (∫x in Ioi 0, f x)=_
  linarith

/-- A Gaussian absorbs the actual exponential Abel bound uniformly in its damping. -/
theorem integrable_exp_bound {p : ℝ} (hp : 0<p) :
    Integrable (fun x : ℝ => Real.exp (-p*x^2)*Real.exp (1+|x|)) := by
  apply ((integrable_exp_neg_mul_sq (show 0<p/2 by positivity)).const_mul
    (Real.exp (1+1/(2*p)))).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := sq_nonneg (p*|x|-1)
  have hid : p*(1/(2*p))=1/2 := by field_simp
  rw [sub_sq,mul_pow,sq_abs] at hsq
  have h : |x|≤(p/2)*x^2+1/(2*p) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  linarith

end DirichletWeylBound.GaussianCosineIntegration
