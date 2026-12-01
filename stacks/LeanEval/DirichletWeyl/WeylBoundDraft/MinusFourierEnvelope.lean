module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FourierProfileMinusKernel

def decay (A T X : ℝ) : ℝ := (1+X/(2*T))^(-A)
def derivativeScale (T X : ℝ) : ℝ := T+X*T

lemma decay_pos (A : ℝ) {T X : ℝ} (hT : 0 < T) (hX : 0 < X) : 0 < decay A T X := by
  unfold decay
  positivity

end DirichletWeylBound.FourierProfileMinusKernel
