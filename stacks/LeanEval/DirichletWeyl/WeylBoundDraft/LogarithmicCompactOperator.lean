module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogarithmicCompactOperator
open MeasureTheory
open scoped ContDiff

/-- The literal one-dimensional differential expression in the original normalization. -/
@[expose] def op (g : ℝ → ℂ) (r : ℝ) : ℂ := -deriv (deriv g) r + (1/4:ℂ)*g r

lemma smooth_deriv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.mp hg).2

lemma op_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (op g) :=
  (smooth_deriv (smooth_deriv hg)).neg.add (contDiff_const.mul hg)

lemma op_compact {g : ℝ → ℂ} (hc : HasCompactSupport g) : HasCompactSupport (op g) :=
  hc.deriv.deriv.neg.add hc.mul_left

lemma memLp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc

lemma op_memLp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemLp (op g) 2 volume := memLp (op_smooth hg) (op_compact hc)

lemma deriv_add_fun {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (f+g) = deriv f + deriv g := by
  funext r
  exact deriv_add (hf r) (hg r)

lemma op_add {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    op (f+g) = op f + op g := by
  have h1 := deriv_add_fun (hf.differentiable (by simp)) (hg.differentiable (by simp))
  have h2 := deriv_add_fun ((smooth_deriv hf).differentiable (by simp))
    ((smooth_deriv hg).differentiable (by simp))
  funext r
  simp only [op, h1, h2, Pi.add_apply]
  ring

lemma op_smul (c : ℂ) (g : ℝ → ℂ) : op (c • g) = c • op g := by
  have hd : deriv (c • g) = c • deriv g := funext fun r => deriv_const_smul_field c g
  have hdd : deriv (c • deriv g) = c • deriv (deriv g) :=
    funext fun r => deriv_const_smul_field c (deriv g)
  funext r
  simp only [op, hd, hdd, Pi.smul_apply, smul_eq_mul]
  ring

end DirichletWeylBound.LogarithmicCompactOperator
