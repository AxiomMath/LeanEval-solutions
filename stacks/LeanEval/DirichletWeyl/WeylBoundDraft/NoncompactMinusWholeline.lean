module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NoncompactMinusBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLTransformRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NoncompactMinusWholeline
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

variable (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    (hiφ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize φ x‖*‖BesselK.K 0 x‖) spatial)
    (hiψ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize ψ x‖*‖BesselK.K 0 x‖) spatial)

lemma even (X : ℝ) : Function.Even (CommonSeedMinusBesselConsumer.integrand φ ψ X) := by
  intro t
  have hf := OriginalKLTransformRegularity.even φ t
  have hg := OriginalKLTransformRegularity.even ψ t
  simp only [ofReal_neg,mul_neg] at hf hg
  simp only [CommonSeedMinusBesselConsumer.integrand,ofReal_neg,mul_neg,Real.sinh_neg,
    Real.cosh_neg,BesselK.K_neg_order,hf,hg]
  ring

include hφ hψ heφ heψ hiφ hiψ
lemma integrable {X : ℝ} (hX : 0<X) : Integrable (CommonSeedMinusBesselConsumer.integrand φ ψ X) := by
  have hi := KBesselSpectralForm.integrable_positive (show 0<4*Real.pi*X by positivity)
    (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector φ hφ heφ))
    (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector ψ hψ heψ))
    (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ)
    (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)
    (OriginalKLSpatialRealization.forward_ae φ hφ heφ hiφ)
    (OriginalKLSpatialRealization.forward_ae ψ hψ heψ hiψ)
  have hp : IntegrableOn (CommonSeedMinusBesselConsumer.integrand φ ψ X) (Ioi 0) := by
    apply hi.congr
    exact Filter.Eventually.of_forall fun t => by unfold CommonSeedMinusBesselConsumer.integrand;ring
  have hc : Continuous (CommonSeedMinusBesselConsumer.integrand φ ψ X) := by
    unfold CommonSeedMinusBesselConsumer.integrand
    exact ((((continuous_ofReal.mul (by fun_prop)).mul (by fun_prop)).mul
      ((BesselK.differentiable_K_order (show 0<4*Real.pi*X by positivity)).continuous.comp (by fun_prop))).mul
      (OriginalKLTransformRegularity.continuous φ hφ hiφ)).mul
      (OriginalKLTransformRegularity.continuous ψ hψ hiψ).star
  have hn := EvenCoshProductL1.integrable_even (f:=fun t => ‖CommonSeedMinusBesselConsumer.integrand φ ψ X t‖) (fun t => congrArg (fun z : ℂ => ‖z‖) (even φ ψ X t)) hp.norm
  exact (integrable_norm_iff hc.aestronglyMeasurable).mp hn

lemma full_eq_half {X : ℝ} (hX : 0<X) :
    (∫t : ℝ,CommonSeedMinusBesselConsumer.integrand φ ψ X t)=
      2*∫t : ℝ in Ioi 0,CommonSeedMinusBesselConsumer.integrand φ ψ X t := by
  have hn := integral_comp_neg_Ioi 0 (CommonSeedMinusBesselConsumer.integrand φ ψ X)
  have he (t : ℝ) := even φ ψ X t
  simp only [neg_zero,he] at hn
  have hh := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi
    (integrable φ ψ hφ hψ heφ heψ hiφ hiψ hX)
  rw [compl_Ioi,←hn] at hh
  rw [←hh]
  ring

/-- Literal full-real opposite K identity with genuine spatial hypotheses. -/
theorem value (hmφ : Measurable φ) (hmψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedMinusKernel.value φ ψ X=(4*(X:ℂ)/(Real.pi:ℂ)^2)*
      ∫t : ℝ,CommonSeedMinusBesselConsumer.integrand φ ψ X t := by
  rw [full_eq_half φ ψ hφ hψ heφ heψ hiφ hiψ hX,
    NoncompactMinusBesselIdentity.value φ ψ hφ hψ hmφ hmψ heφ heψ hiφ hiψ hX hi]
  have he : (∫t : ℝ in Ioi 0,(t:ℂ)*(BesselK.K (I*(2*t:ℝ)) (4*Real.pi*X)*
      (Real.sinh (Real.pi*t):ℂ))*(Real.cosh (Real.pi*t):ℂ)*
      OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ))=
      ∫t : ℝ in Ioi 0,CommonSeedMinusBesselConsumer.integrand φ ψ X t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold CommonSeedMinusBesselConsumer.integrand
    ring
  rw [he]
  ring

/-- Adapter to the existing positive-half-line Minus transform, with coefficient 2X/pi. -/
theorem minus_transform (hmφ : Measurable φ) (hmψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedMinusKernel.value φ ψ X=(2*(X:ℂ)/(Real.pi:ℂ))*
      MinusBesselTransform.transform (fun t : ℝ => (Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) (4*Real.pi*X) := by
  rw [value φ ψ hφ hψ heφ heψ hiφ hiψ hmφ hmψ hX hi,
    full_eq_half φ ψ hφ hψ heφ heψ hiφ hiψ hX,MinusBesselTransform.transform]
  have hk (t : ℝ) : MinusBesselTransform.integrand (fun t : ℝ => (Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) (4*Real.pi*X) t=
      CommonSeedMinusBesselConsumer.integrand φ ψ X t := by
    unfold MinusBesselTransform.integrand CommonSeedMinusBesselConsumer.integrand
    ring
  simp_rw [hk]
  push_cast
  ring

end DirichletWeylBound.NoncompactMinusWholeline
