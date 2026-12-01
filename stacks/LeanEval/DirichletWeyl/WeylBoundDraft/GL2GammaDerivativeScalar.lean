module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex Set

/-- Generic Gamma-quotient calculus keeps logarithmic cancellation before taking norms. -/
lemma hasDerivAt_shift_ratio {f : ℂ → ℂ} {w s : ℂ}
    (hw : DifferentiableAt ℂ f w) (hws : DifferentiableAt ℂ f (w+s))
    (h0 : f w ≠ 0) (h1 : f (w+s) ≠ 0) :
    HasDerivAt (fun z : ℂ => f (z+s)/f z)
      ((f (w+s)/f w)*(logDeriv f (w+s)-logDeriv f w)) w := by
  have hd := (hws.hasDerivAt.comp w ((hasDerivAt_id w).add_const s)).div hw.hasDerivAt h0
  refine (hd.congr_deriv ?_ : HasDerivAt (fun z : ℂ => f (z+s)/f z) _ w)
  simp only [logDeriv_apply, Function.comp_apply, id]
  field_simp

lemma nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp only [neg_re, natCast_re] at this
  have := Nat.cast_nonneg (α := ℝ) m
  linarith

lemma iteratedDeriv_inverse_translate (n : ℕ) (a z : ℂ) :
    iteratedDeriv n (fun w : ℂ => (w+a)⁻¹) z =
      (-1 : ℂ)^n * (n.factorial : ℂ) * (z+a)^(-1-(n : ℤ)) := by
  rw [iteratedDeriv_comp_add_const]
  simpa only [iteratedDerivWithin_univ, one_div] using
    (iteratedDerivWithin_one_div (𝕜 := ℂ) n isOpen_univ (mem_univ (z+a)))

end DirichletWeylBound.GL2GammaDerivative
