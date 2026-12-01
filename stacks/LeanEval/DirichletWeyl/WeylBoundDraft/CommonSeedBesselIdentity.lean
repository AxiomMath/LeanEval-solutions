module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedGaussianNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.CommonSeedKernelContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJGaussianScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransformUniqueness

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CommonSeedBesselIdentity
open Complex MeasureTheory Set OriginalCompactKLSpectralProduct PositiveWeightedL2Core
open scoped ComplexConjugate

/-- The independently computed physical and spectral Gaussian transforms agree exactly. -/
lemma gaussian_eq (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d p : ℝ} (ha : 0<a) (hc : 0<c) (hp : 0<p)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) :
    (∫X : ℝ in Ioi 0,(Real.exp (-((4*Real.pi)^2*p)*X^2):ℂ)*
      (CommonSeedUniversalKernel.value φ ψ X/(X:ℂ)))=
    ∫X : ℝ in Ioi 0,(Real.exp (-((4*Real.pi)^2*p)*X^2):ℂ)*
      ((2*I/(Real.pi:ℂ))*CompactJIntegralContinuity.value
        (spatialCore φ hφ ha hφs) (spatialCore ψ hψ hc hψs) (4*Real.pi*X)) := by
  have he (X : ℝ) : (Real.exp (-((4*Real.pi)^2*p)*X^2):ℂ)*
      ((2*I/(Real.pi:ℂ))*CompactJIntegralContinuity.value
        (spatialCore φ hφ ha hφs) (spatialCore ψ hψ hc hψs) (4*Real.pi*X))=
      (2*I/(Real.pi:ℂ))*((Real.exp (-((4*Real.pi)^2*p)*X^2):ℂ)*
        CompactJIntegralContinuity.value (spatialCore φ hφ ha hφs)
          (spatialCore ψ hψ hc hψs) (4*Real.pi*X)) := by ring
  simp_rw [he,←mul_div_assoc]
  rw [CommonSeedGaussianNormalization.gaussian_transform φ ψ hφ hψ ha hc hp hφs hψs,
    integral_const_mul,CompactJGaussianScaling.integral _ _ hp (show 0<4*Real.pi by positivity),
    TestedMacdonaldProduct.positive_spectral _ _ (show 0<1/(8*p) by positivity)]
  push_cast
  ring_nf
  simp only [I_sq]
  ring_nf
  simp only [mul_comm I]

/-- Exact diagonalization of the literal universal geometric kernel by the actual J-Bessel function.
Only continuity and compact support at positive heights are needed. -/
theorem value (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d X : ℝ} (ha : 0<a) (hc : 0<c)
    (hφs : Function.support φ⊆Icc a b) (hψs : Function.support ψ⊆Icc c d) (hX : 0<X) :
    CommonSeedUniversalKernel.value φ ψ X=(2*I*(X:ℂ)/(Real.pi:ℂ))*
      ∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ*
          conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 ψ) := by
  let f := spatialCore φ hφ ha hφs
  let g := spatialCore ψ hψ hc hψs
  let F : ℝ → ℂ := fun x => CommonSeedUniversalKernel.value φ ψ x/(x:ℂ)
  let G : ℝ → ℂ := fun x => (2*I/(Real.pi:ℂ))*CompactJIntegralContinuity.value f g (4*Real.pi*x)
  have hp4 : 0<4*Real.pi := by positivity
  have hF : ContinuousOn F (Ioi 0) :=
    (CommonSeedKernelContinuity.continuous_value φ ψ hφ hψ ha hc hφs hψs).continuousOn.div
      Complex.continuous_ofReal.continuousOn (fun x hx => Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  have hG : ContinuousOn G (Ioi 0) :=
    ((CompactJIntegralContinuity.continuousOn_value f g).comp
      (continuous_const.mul continuous_id).continuousOn (fun x hx => mul_pos hp4 hx)).const_mul _
  have he := GaussianTransformUniqueness.eq_of_integral_eq F G hF hG
    (fun p hp => by
      simpa only [F,←mul_div_assoc] using
        CommonSeedGaussianFubini.integrable_gaussian φ ψ hφ hψ ha hc hp hφs hψs)
    (fun p hp => by
      have hq : 0<p/(4*Real.pi)^2 := div_pos hp (sq_pos_of_pos hp4)
      have hcoeff : (4*Real.pi)^2*(p/(4*Real.pi)^2)=p := by field_simp
      have hi := (CompactJGaussianScaling.integrable f g hq hp4).const_mul (2*I/(Real.pi:ℂ))
      rw [hcoeff] at hi
      apply hi.congr
      apply Filter.Eventually.of_forall
      intro x
      change (2*I/(Real.pi:ℂ))*((Real.exp (-p*x^2):ℂ)*CompactJIntegralContinuity.value f g (4*Real.pi*x))=
        (Real.exp (-p*x^2):ℂ)*((2*I/(Real.pi:ℂ))*CompactJIntegralContinuity.value f g (4*Real.pi*x))
      ring)
    (fun p hp => by
      have hq : 0<p/(4*Real.pi)^2 := div_pos hp (sq_pos_of_pos hp4)
      have hcoeff : (4*Real.pi)^2*(p/(4*Real.pi)^2)=p := by field_simp
      have hh := gaussian_eq φ ψ hφ hψ ha hc hq hφs hψs
      rw [hcoeff] at hh
      exact hh)
  have hx0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hh := (div_eq_iff hx0).mp (he X hX)
  simp_rw [transform_eq φ hφ ha hφs,transform_eq ψ hψ hc hψs]
  change CommonSeedUniversalKernel.value φ ψ X=(2*I*(X:ℂ)/(Real.pi:ℂ))*CompactJIntegralContinuity.value f g (4*Real.pi*X)
  change CommonSeedUniversalKernel.value φ ψ X=((2*I/(Real.pi:ℂ))*CompactJIntegralContinuity.value f g (4*Real.pi*X))*(X:ℂ) at hh
  rw [hh]
  ring

end DirichletWeylBound.CommonSeedBesselIdentity
