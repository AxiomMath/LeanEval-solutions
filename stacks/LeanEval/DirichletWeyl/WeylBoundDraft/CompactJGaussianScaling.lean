module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJIntegralContinuity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactJGaussianScaling
open Complex MeasureTheory Set PositiveWeightedL2Core CompactJIntegralContinuity
open scoped ComplexConjugate

lemma exponent (p c X : ℝ) : -(c^2*p)*X^2= -p*(c*X)^2 := by ring

lemma integrable (f g : core) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    IntegrableOn (fun X : ℝ => (Real.exp (-(c^2*p)*X^2):ℂ)*value f g (c*X)) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*value f g x) 0 hc).mpr
      (by simpa only [mul_zero] using CompactJIntegralContinuity.integrable_gaussian f g hp)
  simpa only [exponent] using hi

/-- Rescaling the actual J argument retains precisely the positive Jacobian 1/c. -/
lemma integral (f g : core) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    (∫X : ℝ in Ioi 0,(Real.exp (-(c^2*p)*X^2):ℂ)*value f g (c*X))=
      (c:ℂ)⁻¹*(-(I/(Real.pi:ℂ))*(Real.sqrt (Real.pi/p):ℂ)*(Real.exp (-(1/(8*p))):ℂ))*
        ∫t : ℝ in Ioi 0,(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) (1/(8*p))*
          CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t) := by
  simp_rw [exponent]
  rw [integral_comp_mul_left_Ioi (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*value f g x) 0 hc,
    mul_zero,Complex.real_smul,Complex.ofReal_inv]
  rw [show (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*value f g x)=
    (-(I/(Real.pi:ℂ))*(Real.sqrt (Real.pi/p):ℂ)*(Real.exp (-(1/(8*p))):ℂ))*
        ∫t : ℝ in Ioi 0,(t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) (1/(8*p))*
          CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t) from
    CompactKLGaussianSpectral.gaussian_transform f g hp]
  ring

end DirichletWeylBound.CompactJGaussianScaling
