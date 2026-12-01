module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AnalyticConjugate
open Complex Filter
open scoped ComplexConjugate Topology

lemma analyticAt_conj_conj {f : ℂ→ℂ} {s : ℂ} (h : AnalyticAt ℂ f (conj s)) :
    AnalyticAt ℂ (fun z=>conj (f (conj z))) s := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have he : ∀ᶠ z in 𝓝 s,DifferentiableAt ℂ f (conj z) :=
    Complex.continuous_conj.continuousAt.eventually (analyticAt_iff_eventually_differentiableAt.mp h)
  filter_upwards [he] with z hz
  simpa only [conj_conj,Function.comp_def] using hz.conj_conj

end DirichletWeylBound.AnalyticConjugate
