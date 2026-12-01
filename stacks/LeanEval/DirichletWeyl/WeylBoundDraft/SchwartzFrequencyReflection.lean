module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzAngularEnergy

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzFrequencyReflection
open Complex MeasureTheory SchwartzAngularEnergy
open scoped FourierTransform

/-- Literal reflection of the original logarithmic Schwartz seed. -/
@[expose] def reflect : SchwartzMap ℝ ℂ→L[ℂ] SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E:=ℝ)).toContinuousLinearEquiv

lemma reflect_apply (g : SchwartzMap ℝ ℂ) (x : ℝ) : reflect g x=g (-x) := rfl

lemma reflect_reflect (g : SchwartzMap ℝ ℂ) : reflect (reflect g)=g := by
  ext x
  simp only [reflect_apply,neg_neg]

lemma transform_reflect (g : SchwartzMap ℝ ℂ) (t : ℝ) : transform (reflect g) t=transform g (-t) := by
  have hn := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (g : ℝ→ℂ) (t/(2*Real.pi))
  change 𝓕 (fun x : ℝ=>g (-x)) (t/(2*Real.pi))=𝓕 (g : ℝ→ℂ) (-(t/(2*Real.pi))) at hn
  change 𝓕 (fun x : ℝ=>g (-x)) (t/(2*Real.pi))=𝓕 (g : ℝ→ℂ) ((-t)/(2*Real.pi))
  simpa only [neg_div] using hn

lemma norm_reflect_L2 (g : SchwartzMap ℝ ℂ) : ‖(reflect g).toLp 2 volume‖=‖g.toLp 2 volume‖ := by
  have he : (reflect g).toLp 2 volume=Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg (volume : Measure ℝ)) (g.toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [(reflect g).coeFn_toLp 2 volume,Lp.coeFn_compMeasurePreserving (g.toLp 2 volume) (Measure.measurePreserving_neg (volume : Measure ℝ)),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (g.coeFn_toLp 2 volume)]
      with t ht hr hg
    exact ht.trans (by rw [reflect_apply]; exact (hr.trans hg).symm)
  rw [he,LinearIsometry.norm_map]

end DirichletWeylBound.SchwartzFrequencyReflection
