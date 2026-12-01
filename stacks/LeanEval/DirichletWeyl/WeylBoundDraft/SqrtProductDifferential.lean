module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNormalizedExponential

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SqrtProductDifferential
open Complex TernaryThetaNormalizedExponential

def first (v : ℝ) : ℂ := (Real.sqrt v : ℂ) / (2 * (v : ℂ))
def second (v : ℝ) : ℂ := -(Real.sqrt v : ℂ) / (4 * (v : ℂ)^2)

lemma derivative_first {v : ℝ} (hv : 0 < v) : HasDerivAt first (second v) v := by
  convert TernaryThetaNormalizedExponential.derivative_first hv 0 0 using 1
  · funext t
    simp [first,TernaryThetaNormalizedExponential.first,value]
    ring
  · simp [second,TernaryThetaNormalizedExponential.second,value]
    ring

lemma derivative_product {f : ℝ → ℂ} {v : ℝ} {f' : ℂ}
    (hv : 0 < v) (hf : HasDerivAt f f' v) :
    HasDerivAt (fun t => (Real.sqrt t : ℂ) * f t)
      (first v * f v + (Real.sqrt v : ℂ) * f') v :=
  (sqrt_derivative hv).mul hf

lemma derivative_product_first {f g : ℝ → ℂ} {v : ℝ} {g' : ℂ}
    (hv : 0 < v) (hf : HasDerivAt f (g v) v) (hg : HasDerivAt g g' v) :
    HasDerivAt (fun t => first t * f t + (Real.sqrt t : ℂ) * g t)
      (second v * f v + (Real.sqrt v : ℂ) / (v : ℂ) * g v + (Real.sqrt v : ℂ) * g') v := by
  refine (((derivative_first hv).mul hf).fun_add ((sqrt_derivative hv).mul hg)).congr_deriv ?_
  simp only [first]
  ring

end DirichletWeylBound.SqrtProductDifferential
