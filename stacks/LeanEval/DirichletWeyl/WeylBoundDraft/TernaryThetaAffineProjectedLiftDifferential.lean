module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedLiftDifferential
open UpperHalfPlane Complex MeasureTheory Set Filter
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing EisensteinSpatialKernel
open TernaryThetaAffineProjectedRegularity TernaryThetaKernelDifferential
variable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (r : Residues (width N) (period N))

def integrand (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (r : Residues (width N) (period N)) (j k : ℕ) (p : Plane) (z : ℍ) : ℂ :=
  star (F z)*kernelJet odd N r z j k p

lemma even_kernel_formula (z τ : ℍ) :
    weightedDelta (1/2) (fun t => TernaryThetaAffineProjectedKernels.even N r z t) τ =
      (Real.sqrt τ.im:ℂ) * (-(τ.im:ℂ)^2 *
        (kernelJet false N r z 2 0 (τ.re,τ.im)+kernelJet false N r z 0 2 (τ.re,τ.im))+
        Complex.I*(τ.im:ℂ)/2 * kernelJet false N r z 1 0 (τ.re,τ.im)-
        3*(τ.im:ℂ)/2 * kernelJet false N r z 0 1 (τ.re,τ.im)) := by
  rw [weightedDelta_eq (1/2) _ (TernaryThetaCosetTauDifferential.normalizedJet (kernelJet false N r z))
    (fun t => even_kernel_eq N r z t)]
  exact TernaryThetaCosetTauDifferential.weight_formula _ (kernelJet_derivatives false N r z) τ.re τ.im τ.im_pos

include hd hF in
/-- The actual weight-half differential operator passes through the original absolutely
convergent principal-domain integral, retaining the exact effective covering degree. -/
lemma even_weightedDelta_lift (τ : ℍ) :
    weightedDelta (1/2) (TernaryThetaAffineProjectedLifts.even N F r) τ =
      (coveringDegree N:ℂ)⁻¹ * ∫ z in domain N, star (F z)*
        weightedDelta (1/2) (fun t => TernaryThetaAffineProjectedKernels.even N r z t) τ := by
  rw [weightedDelta_eq (1/2) _ (TernaryThetaCosetTauDifferential.normalizedJet (liftJet false N F r)) (even_lift_eq N F hF hd r)]
  rw [TernaryThetaCosetTauDifferential.weight_formula _ (liftJet_derivatives false N F hF hd r) τ.re τ.im τ.im_pos]
  let p : Plane := (τ.re,τ.im)
  have he : (fun z => star (F z)*weightedDelta (1/2) (fun t => TernaryThetaAffineProjectedKernels.even N r z t) τ) =
      fun z => (Real.sqrt τ.im:ℂ) * (-(τ.im:ℂ)^2 * (integrand false N F r 2 0 p z+integrand false N F r 0 2 p z)+
        Complex.I*(τ.im:ℂ)/2 * integrand false N F r 1 0 p z-3*(τ.im:ℂ)/2*integrand false N F r 0 1 p z) := by
    funext z
    rw [even_kernel_formula]
    unfold integrand p
    ring
  have h20 := integrable_kernelJet false N F hF hd r 2 0 (p:=p) τ.im_pos
  have h02 := integrable_kernelJet false N F hF hd r 0 2 (p:=p) τ.im_pos
  have h10 := integrable_kernelJet false N F hF hd r 1 0 (p:=p) τ.im_pos
  have h01 := integrable_kernelJet false N F hF hd r 0 1 (p:=p) τ.im_pos
  have hsub := integral_sub (((h20.add h02).const_mul (-(τ.im:ℂ)^2)).add (h10.const_mul (Complex.I*(τ.im:ℂ)/2))) (h01.const_mul (3*(τ.im:ℂ)/2))
  have hadd := integral_add ((h20.add h02).const_mul (-(τ.im:ℂ)^2)) (h10.const_mul (Complex.I*(τ.im:ℂ)/2))
  have hsum := integral_add h20 h02
  simp only [Pi.add_apply] at hsub hadd hsum
  rw [he,integral_const_mul]
  simp only [integrand]
  rw [hsub,hadd]
  simp only [integral_const_mul,hsum,liftJet,
    integral_kernelJet false N F hF hd r 2 0 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet false N F hF hd r 0 2 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet false N F hF hd r 1 0 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet false N F hF hd r 0 1 (p := (τ.re,τ.im)) τ.im_pos,p]
  ring

lemma odd_kernel_formula (z τ : ℍ) :
    weightedDelta (-1/2) (fun t => TernaryThetaAffineProjectedKernels.odd N r z t) τ=
      OddSqrtProductDifferential.value τ.im*(-(τ.im:ℂ)^2*
        (kernelJet true N r z 2 0 (τ.re,τ.im)+kernelJet true N r z 0 2 (τ.re,τ.im))-
          Complex.I*(τ.im:ℂ)/2*kernelJet true N r z 1 0 (τ.re,τ.im)-
            5*(τ.im:ℂ)/2*kernelJet true N r z 0 1 (τ.re,τ.im)) := by
  rw [weightedDelta_eq (-1/2) _ (TernaryThetaRamifiedOddTauDifferential.normalizedJet (kernelJet true N r z))
    (fun t => odd_kernel_eq N r z t)]
  exact TernaryThetaRamifiedOddTauDifferential.weight_formula _ (kernelJet_derivatives true N r z) τ.re τ.im τ.im_pos

include hd hF in
lemma odd_weightedDelta_lift (τ : ℍ) :
    weightedDelta (-1/2) (TernaryThetaAffineProjectedLifts.odd N F r) τ=
      (coveringDegree N:ℂ)⁻¹*∫z in domain N,star (F z)*
        weightedDelta (-1/2) (fun t => TernaryThetaAffineProjectedKernels.odd N r z t) τ := by
  rw [weightedDelta_eq (-1/2) _ (TernaryThetaRamifiedOddTauDifferential.normalizedJet (liftJet true N F r)) (odd_lift_eq N F hF hd r)]
  rw [TernaryThetaRamifiedOddTauDifferential.weight_formula _ (liftJet_derivatives true N F hF hd r) τ.re τ.im τ.im_pos]
  let p : Plane := (τ.re,τ.im)
  have he : (fun z => star (F z)*weightedDelta (-1/2) (fun t => TernaryThetaAffineProjectedKernels.odd N r z t) τ)=
      fun z => OddSqrtProductDifferential.value τ.im*(-(τ.im:ℂ)^2*(integrand true N F r 2 0 p z+integrand true N F r 0 2 p z)-
        Complex.I*(τ.im:ℂ)/2*integrand true N F r 1 0 p z-5*(τ.im:ℂ)/2*integrand true N F r 0 1 p z) := by
    funext z
    rw [odd_kernel_formula]
    unfold integrand p
    ring
  have h20 := integrable_kernelJet true N F hF hd r 2 0 (p:=p) τ.im_pos
  have h02 := integrable_kernelJet true N F hF hd r 0 2 (p:=p) τ.im_pos
  have h10 := integrable_kernelJet true N F hF hd r 1 0 (p:=p) τ.im_pos
  have h01 := integrable_kernelJet true N F hF hd r 0 1 (p:=p) τ.im_pos
  have hsub := integral_sub (((h20.add h02).const_mul (-(τ.im:ℂ)^2)).sub
    (h10.const_mul (Complex.I*(τ.im:ℂ)/2))) (h01.const_mul (5*(τ.im:ℂ)/2))
  have hfirst := integral_sub ((h20.add h02).const_mul (-(τ.im:ℂ)^2)) (h10.const_mul (Complex.I*(τ.im:ℂ)/2))
  have hsum := integral_add h20 h02
  simp only [Pi.add_apply,Pi.sub_apply] at hsub hfirst hsum
  rw [he,integral_const_mul]
  simp only [integrand]
  rw [hsub,hfirst]
  simp only [integral_const_mul,hsum,liftJet,
    integral_kernelJet true N F hF hd r 2 0 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet true N F hF hd r 0 2 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet true N F hF hd r 1 0 (p := (τ.re,τ.im)) τ.im_pos,
    integral_kernelJet true N F hF hd r 0 1 (p := (τ.re,τ.im)) τ.im_pos,p]
  ring

end DirichletWeylBound.TernaryThetaAffineProjectedLiftDifferential
