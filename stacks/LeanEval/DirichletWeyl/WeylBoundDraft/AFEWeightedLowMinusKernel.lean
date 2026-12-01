module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowPlusKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzMinusIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowMinusKernel
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)

include hT hj hk hx hy
lemma raw_integrable {X : ℝ} (hX : 0<X) : Integrable
    (CommonSeedMinusBesselConsumer.integrand (OriginalKLAFEWeightedLow.seed T χ j x)
      (OriginalKLAFEWeightedLow.seed T χ k y) X) := by
  rw [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy]
  exact LogSchwartzMinusIdentity.integrable _ _ (AFEWeightedLowPlusKernel.energy T hT χ j hj x hx)
    (AFEWeightedLowPlusKernel.energy T hT χ k hk y hy) hX

lemma normalization (t : ℝ) :
    (Real.cosh (Real.pi*t):ℂ)*OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedLow.seed T χ j x)*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedLow.seed T χ k y))=
      SpectralTest.lowTest T (t:ℂ)*GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y := by
  rw [OriginalKLAFEWeightedLow.transform T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.transform T hT χ k hk y hy,mul_assoc,AFEWeightedLowPacket.product T χ j k hy]
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne')]

/-- Exact mixed opposite kernel with the true two AFE weights left inside the spectral test. -/
theorem minus_transform {X : ℝ} (hX : 0<X) :
    CommonSeedMinusKernel.value (OriginalKLAFEWeightedLow.seed T χ j x)
      (OriginalKLAFEWeightedLow.seed T χ k y) X=
      (2*(X:ℂ)/(Real.pi:ℂ))*MinusBesselTransform.transform
        (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)*GL2AFEWeight.weight χ j t x*
          GL2AFEWeight.weight χ k t y) (4*Real.pi*X) := by
  have h := LogSchwartzMinusIdentity.minus_transform _ _ (AFEWeightedLowPlusKernel.energy T hT χ j hj x hx)
    (AFEWeightedLowPlusKernel.energy T hT χ k hk y hy) hX
  rw [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy] at h
  simpa only [normalization T hT χ j k hj hk x y hx hy] using h

lemma spectral_integrable {X : ℝ} (hX : 0<X) : Integrable
    (MinusBesselTransform.integrand (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) (4*Real.pi*X)) := by
  apply (raw_integrable T hT χ j k hj hk x y hx hy hX).congr
  filter_upwards [] with t
  have hn := normalization T hT χ j k hj hk x y hx hy t
  unfold CommonSeedMinusBesselConsumer.integrand MinusBesselTransform.integrand
  dsimp only
  rw [←hn]
  ring

lemma physical_integrable {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedMinusKernel.integrand
      (OriginalKLAFEWeightedLow.seed T χ j x) (OriginalKLAFEWeightedLow.seed T χ k y) X))
        ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  rw [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy]
  exact LogSchwartzMinusIdentity.physical_integrable _ _ hX

end DirichletWeylBound.AFEWeightedLowMinusKernel
