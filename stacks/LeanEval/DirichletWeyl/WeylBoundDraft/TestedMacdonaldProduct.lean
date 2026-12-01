module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldConvolutionForward
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialCompleteness
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactKLSpectralProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TestedMacdonaldProduct
open Complex MeasureTheory Set MacdonaldProductCoordinates MacdonaldKernelBounds
open KLHilbertMeasures PositiveWeightedL2Core
open scoped ComplexConjugate

/-- Literal tested spatial product in the genuine logarithmic measure. -/
def spatial (f g : core) (d : ℝ) : ℂ :=
  ∫b : Positive,∫a : Positive,f.val a*conj (g.val b)*(weight a b d:ℂ)
    ∂KLHilbertMeasures.spatial ∂KLHilbertMeasures.spatial

lemma spatial_eq_inner (f g : core) {d : ℝ} (hd : 0<d) :
    spatial f g d=2*inner ℂ (toLp KLHilbertMeasures.spatial g)
      (MacdonaldConvolutionForward.vector f hd) := by
  rw [L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [toLp_ae KLHilbertMeasures.spatial g,MacdonaldConvolutionForward.vector_ae f hd] with b hg hf
  rw [hg,hf,RCLike.inner_apply,MacdonaldConvolution.value]
  rw [←integral_const_mul]
  have he (a : Positive) : f.val a*conj (g.val b)*(weight a b d:ℂ)=
      2*(conj (g.val b)*((1/2:ℂ)*((weight b a d:ℂ)*f.val a))) := by
    rw [weight_symm (a:ℝ) b d]
    ring
  simp_rw [he,integral_const_mul]
  ring

/-- Exact paired Macdonald/KL product identity using proved full spatial completeness. -/
theorem spectral (f g : core) {d : ℝ} (hd : 0<d) :
    spatial f g d=2*∫t : Positive,BesselK.K (I*(t:ℝ)) d*
      CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t) ∂spectral := by
  rw [spatial_eq_inner f g hd,←KLHilbertIsometry.inner_forward,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [KLHilbertAdjoint.forward_ae g,MacdonaldConvolutionForward.forward_vector f hd] with t hg hf
  rw [hg,hf,RCLike.inner_apply]
  rfl

/-- Positive-real-axis spectral form with the exact 4/pi² normalization. -/
theorem positive_spectral (f g : core) {d : ℝ} (hd : 0<d) :
    spatial f g d=(4/(Real.pi:ℂ)^2)*∫t : ℝ in Ioi 0,
      (t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) d*
        CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t) := by
  rw [TestedMacdonaldProduct.spectral f g hd,
    integral_spectral (fun t : ℝ => BesselK.K (I*t) d*
      CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t))]
  simp only [spectralWeight,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  simp_rw [show ∀t : ℝ,((2:ℂ)/(Real.pi:ℂ)^2*(t:ℂ)*(Real.sinh (Real.pi*t):ℂ))*
      (BesselK.K (I*t) d*CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t))=
    (2/(Real.pi:ℂ)^2)*((t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) d*
      CompactKLSpectralProduct.forward f t*conj (CompactKLSpectralProduct.forward g t)) from fun _ => by ring]
  rw [integral_const_mul]
  ring

end DirichletWeylBound.TestedMacdonaldProduct
