module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
import all Mathlib.Basic.Real.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaNormalizedExponential
open Complex

def value (A B : ℂ) (v : ℝ) : ℂ := (Real.sqrt v : ℂ) * exp (A * (v : ℂ) + B)

def first (A B : ℂ) (v : ℝ) : ℂ := (A + 1 / (2 * (v : ℂ))) * value A B v

def second (A B : ℂ) (v : ℝ) : ℂ :=
  (A ^ 2 + A / (v : ℂ) - 1 / (4 * (v : ℂ) ^ 2)) * value A B v

lemma sqrt_derivative {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => (Real.sqrt t : ℂ)) ((Real.sqrt v : ℂ) / (2 * (v : ℂ))) v := by
  have hs : (Real.sqrt v : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv.le
  have hs0 : (Real.sqrt v : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  convert (Real.hasDerivAt_sqrt hv.ne').ofReal_comp using 1
  push_cast
  field_simp
  linear_combination hs

lemma derivative {v : ℝ} (hv : 0 < v) (A B : ℂ) :
    HasDerivAt (value A B) (first A B v) v := by
  refine ((sqrt_derivative hv).mul
    (((((hasDerivAt_id v).ofReal_comp).const_mul A).add_const B).cexp) :
      HasDerivAt (value A B) _ v).congr_deriv ?_
  dsimp [first, value]
  field_simp
  ring

lemma derivative_first {v : ℝ} (hv : 0 < v) (A B : ℂ) :
    HasDerivAt (first A B) (second A B v) v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h := ((hasDerivAt_const v (1 : ℂ)).div
    (((hasDerivAt_id v).ofReal_comp).const_mul 2) (mul_ne_zero two_ne_zero hv0)).const_add A
  refine (h.mul (derivative hv A B) : HasDerivAt (first A B) _ v).congr_deriv ?_
  dsimp [second, first]
  field_simp
  ring

lemma second_derivative {v : ℝ} (hv : 0 < v) (A B : ℂ) :
    deriv (deriv (value A B)) v = second A B v := by
  have he : deriv (value A B) =ᶠ[nhds v] first A B := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact (derivative ht A B).deriv
  exact he.deriv_eq.trans (derivative_first hv A B).deriv

/-- Chain rule for the actual exponential of a real majorant. -/
lemma exp_chain {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) (A B C : ℂ) :
    HasDerivAt (fun t => C * exp (A * (f t : ℂ) + B))
      (A * (f' : ℂ) * (C * exp (A * (f x : ℂ) + B))) x := by
  refine ((((hf.ofReal_comp.const_mul A).add_const B).cexp).const_mul C :
    HasDerivAt (fun t => C * exp (A * (f t : ℂ) + B)) _ x).congr_deriv ?_
  ring

/-- Differentiation of the first jet, using two genuine derivative witnesses. -/
lemma exp_chain_first {f g : ℝ → ℝ} {x g' : ℝ}
    (hf : HasDerivAt f (g x) x) (hg : HasDerivAt g g' x) (A B C : ℂ) :
    HasDerivAt (fun t => A * (g t : ℂ) * (C * exp (A * (f t : ℂ) + B)))
      ((A ^ 2 * (g x : ℂ) ^ 2 + A * (g' : ℂ)) *
        (C * exp (A * (f x : ℂ) + B))) x := by
  refine ((hg.ofReal_comp.const_mul A).mul (exp_chain hf A B C) :
    HasDerivAt (fun t => A * (g t : ℂ) * (C * exp (A * (f t : ℂ) + B))) _ x).congr_deriv ?_
  ring

end DirichletWeylBound.TernaryThetaNormalizedExponential
