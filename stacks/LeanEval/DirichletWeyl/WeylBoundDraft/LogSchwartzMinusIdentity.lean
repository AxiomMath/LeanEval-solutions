module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NoncompactMinusWholeline
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCommonSeedBesselIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LogSchwartzMinusIdentity
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped SchwartzMap ComplexConjugate

lemma physical_integrable (F G : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedMinusKernel.integrand
      (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  apply (UniversalLogKernelCoordinates.integrable F G hX).norm.mono'
    (MinusKernelCutoffLimit.measurable_integrand
      (LogSchwartzSeed.measurable F.continuous.measurable)
      (LogSchwartzSeed.measurable G.continuous.measurable) X).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => (MinusKernelCutoffLimit.norm_integrand_eq _ _ X z.1 z.2).le

variable (F G : 𝓢(ℝ,ℂ))
    (heF : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed F y‖^2/y^2) (Ioi 0))
    (heG : IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed G y‖^2/y^2) (Ioi 0))

include heF heG
lemma integrable {X : ℝ} (hX : 0<X) :
    Integrable (CommonSeedMinusBesselConsumer.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X) :=
  NoncompactMinusWholeline.integrable _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) heF heG
    (SchwartzCommonSeedBesselIdentity.integrable_majorant F)
    (SchwartzCommonSeedBesselIdentity.integrable_majorant G) hX

/-- Actual mixed logarithmic Schwartz seeds, with finite original spatial energy. -/
theorem value {X : ℝ} (hX : 0<X) :
    CommonSeedMinusKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X=
      (4*(X:ℂ)/(Real.pi:ℂ)^2)*∫t : ℝ,
        CommonSeedMinusBesselConsumer.integrand (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X t :=
  NoncompactMinusWholeline.value _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) heF heG
    (SchwartzCommonSeedBesselIdentity.integrable_majorant F)
    (SchwartzCommonSeedBesselIdentity.integrable_majorant G)
    (LogSchwartzSeed.measurable F.continuous.measurable) (LogSchwartzSeed.measurable G.continuous.measurable)
    hX (physical_integrable F G hX)

theorem minus_transform {X : ℝ} (hX : 0<X) :
    CommonSeedMinusKernel.value (LogSchwartzSeed.seed F) (LogSchwartzSeed.seed G) X=
      (2*(X:ℂ)/(Real.pi:ℂ))*MinusBesselTransform.transform (fun t : ℝ => (Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed F)*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (LogSchwartzSeed.seed G))) (4*Real.pi*X) :=
  NoncompactMinusWholeline.minus_transform _ _ (LogSchwartzSeed.continuousOn F.continuous)
    (LogSchwartzSeed.continuousOn G.continuous) heF heG
    (SchwartzCommonSeedBesselIdentity.integrable_majorant F)
    (SchwartzCommonSeedBesselIdentity.integrable_majorant G)
    (LogSchwartzSeed.measurable F.continuous.measurable) (LogSchwartzSeed.measurable G.continuous.measurable)
    hX (physical_integrable F G hX)

end DirichletWeylBound.LogSchwartzMinusIdentity
