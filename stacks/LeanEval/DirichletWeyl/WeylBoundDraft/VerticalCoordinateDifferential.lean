module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.VerticalCoordinateDifferential
open Complex CompactEuclideanGreen
open scoped ContDiff

lemma D_vertical {f : ℝ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z.im) (v : ℂ) :
    D (fun w : ℂ => (f w.im : ℂ)) v z = ((deriv f z.im : ℝ) : ℂ) * (v.im : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (hf.hasDerivAt.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv
  simpa only [D,Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self,Complex.imCLM_apply,Complex.ofRealCLM_apply,
    smul_eq_mul,Complex.ofReal_mul,mul_comm] using he

lemma lap_vertical {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    hypLap (fun w : ℂ => (f w.im : ℂ)) z = -(z.im : ℂ)^2 * ((deriv (deriv f) z.im : ℝ) : ℂ) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  have h1 : D (fun w : ℂ => (f w.im : ℂ)) 1 = fun _ => (0 : ℂ) := by
    funext w
    rw [D_vertical ((hf.differentiable (by simp)).differentiableAt),Complex.one_im,
      Complex.ofReal_zero,mul_zero]
  have hi : D (fun w : ℂ => (f w.im : ℂ)) Complex.I = fun w => ((deriv f w.im : ℝ) : ℂ) := by
    funext w
    rw [D_vertical ((hf.differentiable (by simp)).differentiableAt),Complex.I_im,
      Complex.ofReal_one,mul_one]
  have hz : D (fun _ : ℂ => (0 : ℂ)) 1 z = 0 := by simp [D]
  rw [hypLap,lap,h1,hi,hz,D_vertical ((hd.differentiable (by simp)).differentiableAt),
    Complex.I_im,Complex.ofReal_one,mul_one,zero_add]
  ring

end DirichletWeylBound.VerticalCoordinateDifferential
