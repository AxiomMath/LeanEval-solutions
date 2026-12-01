module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSpatialRealization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLTransformRegularity
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures

lemma continuous (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (hi : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize φ x‖*‖BesselK.K 0 x‖) spatial) :
    Continuous (fun t : ℝ => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ) := by
  simp_rw [OriginalKLSpatialRealization.transform_eq]
  exact KLIntegrableForward.continuous_raw (OriginalKLSpatialRealization.continuous hφ) hi

lemma even (φ : ℝ→ℂ) : Function.Even (fun t : ℝ => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ) := by
  intro t
  change OriginalPoincareBessel.transform (I*((-t:ℝ):ℂ)) 1 φ=OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ
  rw [OriginalKLSpatialRealization.transform_eq φ (-t),OriginalKLSpatialRealization.transform_eq φ t]
  simp only [KLIntegrableForward.raw,ofReal_neg,mul_neg,BesselK.K_neg_order]

end DirichletWeylBound.OriginalKLTransformRegularity
