module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KBesselSpectralForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLSpatialCutoffs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedMinusBesselConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusKernelCutoffLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NoncompactMinusBesselIdentity
open Complex MeasureTheory Set Filter PositiveWeightedL2Core KLHilbertMeasures
open scoped Topology ComplexConjugate

lemma compact_value (φ ψ : ℝ→ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hX : 0<X) :
    CommonSeedMinusKernel.value φ ψ X=4*(X:ℂ)*
      KBesselSpectralForm.form (show 0<4*Real.pi*X by positivity)
        (KLHilbertIsometry.forward (toLp spatial (OriginalCompactKLSpectralProduct.spatialCore φ hφ ha hφs)))
        (KLHilbertIsometry.forward (toLp spatial (OriginalCompactKLSpectralProduct.spatialCore ψ hψ hc hψs))) := by
  let f := OriginalCompactKLSpectralProduct.spatialCore φ hφ ha hφs
  let g := OriginalCompactKLSpectralProduct.spatialCore ψ hψ hc hψs
  have hx : 0<4*Real.pi*X := by positivity
  have hf := KLHilbertAdjoint.forward_ae f
  have hg := KLHilbertAdjoint.forward_ae g
  have he := KBesselSpectralForm.form_eq_positive hx
    (KLHilbertIsometry.forward (toLp spatial f)) (KLHilbertIsometry.forward (toLp spatial g))
    (CompactKLSpectralProduct.forward f) (CompactKLSpectralProduct.forward g) hf hg
  rw [CommonSeedMinusBesselConsumer.minus_transform φ ψ hφ hψ ha hc hφs hψs hX]
  simp_rw [OriginalCompactKLSpectralProduct.transform_eq φ hφ ha hφs,
    OriginalCompactKLSpectralProduct.transform_eq ψ hψ hc hψs]
  change _=4*(X:ℂ)*KBesselSpectralForm.form hx
    (KLHilbertIsometry.forward (toLp spatial f)) (KLHilbertIsometry.forward (toLp spatial g))
  rw [he,MinusBesselTransform.transform]
  have hi : (∫t : ℝ in Ioi 0, MinusBesselTransform.integrand
      (fun t => (Real.cosh (Real.pi*t):ℂ)*CompactKLSpectralProduct.forward f t*
        conj (CompactKLSpectralProduct.forward g t)) (4*Real.pi*X) t) =
      ∫t : ℝ in Ioi 0,(t:ℂ)*(BesselK.K (I*(2*t:ℝ)) (4*Real.pi*X)*
        (Real.sinh (Real.pi*t):ℂ))*(Real.cosh (Real.pi*t):ℂ)*
        CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold MinusBesselTransform.integrand
    ring
  rw [hi]
  push_cast
  ring

/-- The literal noncompact universal kernel is the continuous extension of its actual compact
Bessel form. Every premise here is a genuine spatial integrability hypothesis. -/
theorem value_form (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedMinusKernel.value φ ψ X=4*(X:ℂ)*
      KBesselSpectralForm.form (show 0<4*Real.pi*X by positivity)
        (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector φ hφ heφ))
        (KLHilbertIsometry.forward (OriginalKLSpatialRealization.vector ψ hψ heψ)) := by
  have hx : 0<4*Real.pi*X := by positivity
  have ht := (KBesselSpectralForm.tendsto_form hx
    (OriginalKLSpatialCutoffs.tendsto_forward φ hφ heφ)
    (OriginalKLSpatialCutoffs.tendsto_forward ψ hψ heψ)).const_mul (4*(X:ℂ))
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [←prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  have hu := (MinusKernelCutoffLimit.tendsto_value hmφ hmψ hX hi).comp hd
  apply tendsto_nhds_unique hu
  apply ht.congr'
  exact Eventually.of_forall fun n => (compact_value
    (PositiveSeedApproximation.approximation n φ) (PositiveSeedApproximation.approximation n ψ)
    (PositiveSeedApproximation.continuous n hφ) (PositiveSeedApproximation.continuous n hψ)
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos n))
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos n))
    (PositiveSeedApproximation.support n φ) (PositiveSeedApproximation.support n ψ) hX).symm

/-- Actual noncompact positive-spectrum K formula, including the original transform and exact 8X/pi². -/
theorem value (φ ψ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (hψ : ContinuousOn ψ (Ioi 0))
    (hmφ : Measurable φ) (hmψ : Measurable ψ)
    (heφ : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (heψ : IntegrableOn (fun y : ℝ => ‖ψ y‖^2/y^2) (Ioi 0))
    (hiφ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize φ x‖*‖BesselK.K 0 x‖) spatial)
    (hiψ : Integrable (fun x : Positive => ‖OriginalKLSpatialRealization.realize ψ x‖*‖BesselK.K 0 x‖) spatial)
    {X : ℝ} (hX : 0<X)
    (hi : Integrable (Function.uncurry (CommonSeedMinusKernel.integrand φ ψ X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    CommonSeedMinusKernel.value φ ψ X=(8*(X:ℂ)/(Real.pi:ℂ)^2)*
      ∫t : ℝ in Ioi 0,(t:ℂ)*
        (BesselK.K (I*(2*t:ℝ)) (4*Real.pi*X)*(Real.sinh (Real.pi*t):ℂ))*(Real.cosh (Real.pi*t):ℂ)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ) := by
  rw [value_form φ ψ hφ hψ hmφ hmψ heφ heψ hX hi,
    KBesselSpectralForm.form_eq_positive _ _ _
      (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ)
      (fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ)
      (OriginalKLSpatialRealization.forward_ae φ hφ heφ hiφ)
      (OriginalKLSpatialRealization.forward_ae ψ hψ heψ hiψ)]
  ring

end DirichletWeylBound.NoncompactMinusBesselIdentity
