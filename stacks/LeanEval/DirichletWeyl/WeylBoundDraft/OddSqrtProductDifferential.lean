module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSummandDifferential

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.OddSqrtProductDifferential
open Complex TernaryThetaNormalizedExponential

def value (v : ℝ) : ℂ := (v:ℂ)*(Real.sqrt v:ℂ)
def first (v : ℝ) : ℂ := 3*(Real.sqrt v:ℂ)/2
def second (v : ℝ) : ℂ := 3*(Real.sqrt v:ℂ)/(4*(v:ℂ))

lemma derivative {v : ℝ} (hv : 0<v) : HasDerivAt value (first v) v := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  convert (TernaryThetaOddSummandDifferential.derivative_ofReal v).fun_mul (sqrt_derivative hv) using 1
  all_goals try rfl
  simp only [DirichletWeylBound.OddSqrtProductDifferential.first]
  field_simp
  ring

lemma derivative_first {v : ℝ} (hv : 0<v) : HasDerivAt first (second v) v := by
  convert ((sqrt_derivative hv).const_mul 3).div_const 2 using 1
  all_goals try rfl
  simp only [DirichletWeylBound.OddSqrtProductDifferential.second]
  ring

lemma derivative_product {f : ℝ→ℂ} {v : ℝ} {f' : ℂ}
    (hv : 0<v) (hf : HasDerivAt f f' v) :
    HasDerivAt (fun t => value t*f t) (first v*f v+value v*f') v :=
  (derivative hv).fun_mul hf

lemma derivative_product_first {f g : ℝ→ℂ} {v : ℝ} {g' : ℂ}
    (hv : 0<v) (hf : HasDerivAt f (g v) v) (hg : HasDerivAt g g' v) :
    HasDerivAt (fun t => first t*f t+value t*g t)
      (second v*f v+3*(Real.sqrt v:ℂ)*g v+value v*g') v := by
  convert ((derivative_first hv).fun_mul hf).fun_add ((derivative hv).fun_mul hg) using 1
  all_goals try rfl
  simp only [DirichletWeylBound.OddSqrtProductDifferential.first]
  ring

lemma value_eq_rpow {v : ℝ} (hv : 0<v) : value v=((v^(3/2:ℝ):ℝ):ℂ) := by
  rw [TernaryThetaOddSummandDifferential.height_three_half v hv,ofReal_mul]
  rfl

end DirichletWeylBound.OddSqrtProductDifferential
