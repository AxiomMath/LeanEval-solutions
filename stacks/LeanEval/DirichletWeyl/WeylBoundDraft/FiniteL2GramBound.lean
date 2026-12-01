module
import LeanEval.DirichletWeyl.WeylBoundDraft.BilinearAbsoluteBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteL2GramBound
open Complex MeasureTheory

lemma integral_square {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    (∫a,‖f a‖^2 ∂μ)=‖f‖^2 := by
  have H := congrArg Complex.re (L2.inner_def (𝕜:=ℂ) f f)
  change RCLike.re (inner ℂ f f)=RCLike.re (∫a,inner ℂ (f a) (f a) ∂μ) at H
  rw [←norm_sq_eq_re_inner (𝕜:=ℂ),←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)] at H
  simpa only [inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.ofReal_re] using H.symm

lemma integral_norm_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℂ 2 μ) :
    (∫a,‖inner ℂ (f a) (g a)‖ ∂μ)≤‖f‖*‖g‖ := by
  have H := BilinearAbsoluteBounds.integral_norm_inner g f
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
  simpa only [integral_square,Real.sqrt_sq_eq_abs,abs_norm,mul_comm] using H

lemma integral_norm_sum_inner {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    (F G : PiLp 2 (fun _ : ι=>Lp ℂ 2 μ)) :
    (∫a,‖∑j : ι,inner ℂ (F j a) (G j a)‖ ∂μ)≤‖F‖*‖G‖ := by
  calc
    _ ≤ ∫a,∑j : ι,‖inner ℂ (F j a) (G j a)‖ ∂μ :=
      integral_mono (integrable_finsetSum _ (fun j _=>L2.integrable_inner (F j) (G j))).norm
        (integrable_finsetSum _ (fun j _=>(L2.integrable_inner (F j) (G j)).norm)) (fun a=>norm_sum_le _ _)
    _ = ∑j : ι,∫a,‖inner ℂ (F j a) (G j a)‖ ∂μ :=
      integral_finsetSum _ (fun j _=>(L2.integrable_inner (F j) (G j)).norm)
    _ ≤ ∑j : ι,‖F j‖*‖G j‖ := Finset.sum_le_sum (fun j _=>integral_norm_inner (F j) (G j))
    _ ≤ _ := by
      have H := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j=>‖F j‖) (fun j=>‖G j‖)
      simpa only [←PiLp.norm_sq_eq_of_L2,Real.sqrt_sq_eq_abs,abs_norm] using H

end DirichletWeylBound.FiniteL2GramBound
