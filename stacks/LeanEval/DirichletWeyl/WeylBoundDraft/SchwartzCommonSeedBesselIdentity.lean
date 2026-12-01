module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NoncompactWholelineBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLLogSchwartzForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalLogKernelCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SchwartzCommonSeedBesselIdentity
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped SchwartzMap ComplexConjugate

lemma realize_eq (F : 𝓢(ℝ,ℂ)) {x : ℝ} (hx : 0<x) :
    OriginalKLSpatialRealization.realize (LogSchwartzSeed.seed F) x=
      KLLogSchwartzForward.value (F.compSubConstCLM ℂ (Real.log (2*Real.pi))) x := by
  have hc : 0<2*Real.pi := by positivity
  have hs : (Real.sqrt (x/(2*Real.pi)):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hx hc)).ne'
  simp only [OriginalKLSpatialRealization.realize,LogSchwartzSeed.seed,
    KLLogSchwartzForward.value,SchwartzMap.compSubConstCLM_apply]
  rw [mul_div_cancel_left₀ _ hs,Real.log_div hx.ne' hc.ne']

/-- No extra decay premise is needed to identify the actual forward of a logarithmic Schwartz seed. -/
lemma integrable_majorant (F : 𝓢(ℝ,ℂ)) :
    Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize (LogSchwartzSeed.seed F) x‖*
      ‖BesselK.K 0 x‖) spatial := by
  apply (KLLogSchwartzForward.integrable_majorant (F.compSubConstCLM ℂ (Real.log (2*Real.pi)))).congr
  exact Filter.Eventually.of_forall fun x => by dsimp only; rw [realize_eq F x.property]

variable (F G : 𝓢(ℝ,ℂ))
    (heF : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (heG : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed G y‖^2/y^2) (Ioi 0))

include heF heG

/-- Genuine positive-spectrum noncompact formula for the actual logarithmic seeds. -/
theorem positive {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ in Ioi 0,(t:ℂ)*
        (BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)-BesselJ.J (-(I*(2*t:ℝ))) (4*Real.pi*X))*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed G)) :=
  NoncompactCommonSeedBesselIdentity.value _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) (LogSchwartzSeed.measurable F.continuous.measurable)
    (LogSchwartzSeed.measurable G.continuous.measurable) heF heG
    (integrable_majorant F) (integrable_majorant G) hX (UniversalLogKernelCoordinates.integrable F G hX)

/-- Genuine whole-line formula. The original continuous even transforms control the central order. -/
theorem value {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed G)) :=
  NoncompactWholelineBesselIdentity.value _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) heF heG (integrable_majorant F) (integrable_majorant G)
    (LogSchwartzSeed.measurable F.continuous.measurable) (LogSchwartzSeed.measurable G.continuous.measurable)
    hX (UniversalLogKernelCoordinates.integrable F G hX)

lemma integrable {x : ℝ} (hx : 0<x) : Integrable (fun t : ℝ =>
    (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed G))) :=
  NoncompactWholelineBesselIdentity.integrable _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) heF heG (integrable_majorant F) (integrable_majorant G) hx

end DirichletWeylBound.SchwartzCommonSeedBesselIdentity
