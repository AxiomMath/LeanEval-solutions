module
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrincipalLineReciprocal
open Complex
variable (q : ℕ) [NeZero q]

/-- Entire principal-L regularizer on the zero-free line. -/
def regularL (t : ℝ) : ℂ := DirichletCharacter.LFunctionTrivChar₁ q (1+2*I*t)

lemma point_ne_one {t : ℝ} (ht : t≠0) : (1+2*I*(t:ℂ))≠1 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  exact ht hi

lemma regularL_eq {t : ℝ} (ht : t≠0) :
    regularL q t=(2*I*(t:ℂ))*(1:DirichletCharacter ℂ q).LFunction (1+2*I*t) := by
  unfold regularL DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne (point_ne_one ht)]
  congr 1
  ring

lemma regularL_ne_zero (t : ℝ) : regularL q t≠0 := by
  by_cases ht : t=0
  · subst t
    simpa [regularL] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [regularL_eq q ht]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht))
      (DirichletCharacter.LFunction_ne_zero_of_re_eq_one _ (by simp) (.inr (point_ne_one ht)))

/-- The removable reciprocal-L pole is assigned its analytic value zero. -/
def value (t : ℝ) : ℂ := (2*I*(t:ℂ))/regularL q t

lemma continuous_value : Continuous (value q) := by
  have hp : Continuous (fun t : ℝ => (1+2*I*(t:ℂ))) := by fun_prop
  exact (show Continuous (fun t : ℝ => (2*I*(t:ℂ))) by fun_prop).div
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).continuous.comp hp)
    (regularL_ne_zero q)

@[simp] lemma value_zero : value q 0=0 := by simp [value]

lemma value_eq {t : ℝ} (ht : t≠0) :
    value q t=((1:DirichletCharacter ℂ q).LFunction (1+2*I*t))⁻¹ := by
  rw [value,regularL_eq q ht]
  have h : 2*I*(t:ℂ)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht)
  rw [mul_comm (2*I*(t:ℂ))]
  simpa only [one_mul,one_div] using
    (mul_div_mul_right (1:ℂ) ((1:DirichletCharacter ℂ q).LFunction (1+2*I*t)) h)

end DirichletWeylBound.PrincipalLineReciprocal
