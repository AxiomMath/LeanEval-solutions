module
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.VolumePreservingFourierChange
open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace

lemma fourier_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (A : V≃L[ℝ]V) (hA : MeasurePreserving A) (B : V→V)
    (hAB : ∀ v w,⟪A v,B w⟫=⟪v,w⟫) (f : V→ℂ) (w : V) :
    𝓕 (fun v=>f (A v)) w=𝓕 f (B w) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  have he := hA.integral_comp A.toHomeomorph.measurableEmbedding
    (fun v : V=>Complex.exp (((-2*Real.pi*⟪v,B w⟫:ℝ):ℂ)*Complex.I) • f v)
  rw [←he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v=>by dsimp only; rw [hAB])

end DirichletWeylBound.VolumePreservingFourierChange
