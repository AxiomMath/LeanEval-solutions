module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JDifferenceSpectralForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSpatialCutoffs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniversalKernelCutoffLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NoncompactCommonSeedBesselIdentity
open Complex MeasureTheory Set Filter PositiveWeightedL2Core KLHilbertMeasures
open scoped Topology ComplexConjugate

lemma compact_value (φ ψ : ℝ→ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hX : 0<X) :
    CommonSeedUniversalKernel.value φ ψ X=I*(Real.pi:ℂ)*(X:ℂ)*
      JDifferenceSpectralForm.form (show 0<4*Real.pi*X by positivity)
        (KLHilbertIsometry.forward (toLp spatial (OriginalCompactKLSpectralProduct.spatialCore φ hφ ha hφs)))
        (KLHilbertIsometry.forward (toLp spatial (OriginalCompactKLSpectralProduct.spatialCore ψ hψ hc hψs))) := by
  let f := OriginalCompactKLSpectralProduct.spatialCore φ hφ ha hφs
  let g := OriginalCompactKLSpectralProduct.spatialCore ψ hψ hc hψs
  have hx : 0<4*Real.pi*X := by positivity
  have hf := KLHilbertAdjoint.forward_ae f
  have hg := KLHilbertAdjoint.forward_ae g
  have he := JDifferenceSpectralForm.form_eq_positive hx
    (KLHilbertIsometry.forward (toLp spatial f)) (KLHilbertIsometry.forward (toLp spatial g))
    (CompactKLSpectralProduct.forward f) (CompactKLSpectralProduct.forward g) hf hg
  rw [CommonSeedBesselIdentity.value φ ψ hφ hψ ha hc hφs hψs hX]
  simp_rw [OriginalCompactKLSpectralProduct.transform_eq φ hφ ha hφs,
    OriginalCompactKLSpectralProduct.transform_eq ψ hψ hc hψs]
  change (2*I*(X:ℂ)/(Real.pi:ℂ))*(∫t : ℝ,CompactKLSpectralProduct.kernel f g (4*Real.pi*X) t)=_
  rw [CompactKLGaussianSpectral.full_eq_half f g hx]
  change _=I*(Real.pi:ℂ)*(X:ℂ)*JDifferenceSpectralForm.form hx
    (KLHilbertIsometry.forward (toLp spatial f)) (KLHilbertIsometry.forward (toLp spatial g))
  rw [he]
  unfold CompactKLGaussianSpectral.halfKernel JDifferenceSmoothing.difference
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The literal noncompact universal kernel is the continuous extension of its actual compact
Bessel form. Every premise here is a genuine spatial integrability hypothesis. -/
theorem value_form (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedUniversalKernel.value φ ψ X=I*(Real.pi:ℂ)*(X:ℂ)*
      JDifferenceSpectralForm.form (show 0<4*Real.pi*X by positivity)
        (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector φ hφ heφ))
        (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector ψ hψ heψ)) := by
  have hx : 0<4*Real.pi*X := by positivity
  have ht := (JDifferenceSpectralForm.tendsto_form hx
    (OriginalKLSpatialCutoffs.tendsto_forward φ hφ heφ)
    (OriginalKLSpatialCutoffs.tendsto_forward ψ hψ heψ)).const_mul (I*(Real.pi:ℂ)*(X:ℂ))
  have hu := UniversalKernelCutoffLimit.tendsto_value hmφ hmψ hX hi
  apply tendsto_nhds_unique hu
  apply ht.congr'
  exact Eventually.of_forall fun n => (compact_value
    (PositiveSeedApproximation.approximation n φ) (PositiveSeedApproximation.approximation n ψ)
    (PositiveSeedApproximation.continuous n hφ) (PositiveSeedApproximation.continuous n hψ)
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos n))
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos n))
    (PositiveSeedApproximation.support n φ) (PositiveSeedApproximation.support n ψ) hX).symm

/-- Actual noncompact positive-spectrum J formula, including the original transform and exact 2iX/pi. -/
theorem value (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    (hiφ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize φ x‖*‖BesselK.K 0 x‖) spatial)
    (hiψ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize ψ x‖*‖BesselK.K 0 x‖) spatial)
    {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedUniversalKernel.value φ ψ X=(2*I*(X:ℂ)/(Real.pi:ℂ))*
      ∫t : ℝ in Ioi 0,(t:ℂ)*
        (BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)-BesselJ.J (-(I*(2*t:ℝ))) (4*Real.pi*X))*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ) := by
  rw [value_form φ ψ hφ hψ hmφ hmψ heφ heψ hX hi,
    JDifferenceSpectralForm.form_eq_positive _ _ _
      (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ)
      (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)
      (OriginalKLSpatialRealization.forward_ae φ hφ heφ hiφ)
      (OriginalKLSpatialRealization.forward_ae ψ hψ heψ hiψ)]
  unfold JDifferenceSmoothing.difference
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end DirichletWeylBound.NoncompactCommonSeedBesselIdentity
