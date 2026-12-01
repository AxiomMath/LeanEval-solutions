module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NoncompactCommonSeedBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.JWholelineSpectralForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLTransformRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NoncompactWholelineBesselIdentity
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped ComplexConjugate

variable (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    (hiφ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize φ x‖*‖BesselK.K 0 x‖) spatial)
    (hiψ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize ψ x‖*‖BesselK.K 0 x‖) spatial)

include hφ hψ heφ heψ hiφ hiψ
lemma integrable {x : ℝ} (hx : 0<x) : Integrable (fun t : ℝ =>
    (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)) :=
  JWholelineSpectralForm.integrable_kernel
    (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector φ hφ heφ))
    (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector ψ hψ heψ)) _ _
    (OriginalKLTransformRegularity.continuous φ hφ hiφ) (OriginalKLTransformRegularity.continuous ψ hψ hiψ)
    (OriginalKLTransformRegularity.even φ) (OriginalKLTransformRegularity.even ψ)
    (OriginalKLSpatialRealization.forward_ae φ hφ heφ hiφ)
    (OriginalKLSpatialRealization.forward_ae ψ hψ heψ hiψ) hx

/-- Literal full-line J identity for genuine noncompact original seeds, including order zero. -/
theorem value (hmφ : Measurable φ) (hmψ : Measurable ψ) {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedUniversalKernel.value φ ψ X=(2*I*(X:ℂ)/(Real.pi:ℂ))*
      ∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ) := by
  have hh := JWholelineSpectralForm.full_eq_half
    (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ)
    (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)
    (OriginalKLTransformRegularity.even φ) (OriginalKLTransformRegularity.even ψ) (4*Real.pi*X)
    (integrable φ ψ hφ hψ heφ heψ hiφ hiψ (by positivity))
  rw [NoncompactCommonSeedBesselIdentity.value φ ψ hφ hψ hmφ hmψ heφ heψ hiφ hiψ hX hi]
  exact congrArg (fun z : ℂ => (2*I*(X:ℂ)/(Real.pi:ℂ))*z) hh.symm

end DirichletWeylBound.NoncompactWholelineBesselIdentity
