module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLAFEWeightedLow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowPlusKernel
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)

lemma energy : IntegrableOn (fun u : ℝ =>
    ‖LogSchwartzSeed.seed (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx) u‖^2/u^2) (Ioi 0) := by
  rw [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx]
  exact (OriginalKLAFEWeightedLow.isometry T hT χ j hj x hx).1

include hT hj hk hx hy
/-- Literal mixed original transform formula for the two actual AFE-weighted seeds. -/
theorem value {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAFEWeightedLow.seed T χ j x)
      (OriginalKLAFEWeightedLow.seed T χ k y) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        AFEWeightedLowPacket.packet T χ j x t*conj (AFEWeightedLowPacket.packet T χ k y t) := by
  have h := SchwartzCommonSeedBesselIdentity.value _ _ (energy T hT χ j hj x hx)
    (energy T hT χ k hk y hy) hX
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy,
    OriginalKLAFEWeightedLow.transform T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.transform T hT χ k hk y hy] using h

lemma spectral_integrable {X : ℝ} (hX : 0<X) : Integrable (fun t : ℝ =>
    (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) X*AFEWeightedLowPacket.packet T χ j x t*
      conj (AFEWeightedLowPacket.packet T χ k y t)) := by
  have h := SchwartzCommonSeedBesselIdentity.integrable _ _ (energy T hT χ j hj x hx)
    (energy T hT χ k hk y hy) hX
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    ←OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy,
    OriginalKLAFEWeightedLow.transform T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.transform T hT χ k hk y hy] using h

/-- Genuine spectral-parameter-dependent product weight inside the plus transform. -/
theorem plus_transform {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAFEWeightedLow.seed T χ j x)
      (OriginalKLAFEWeightedLow.seed T χ k y) X=
      ((X:ℂ)/(Real.pi:ℂ))*PlusBesselTransform.transform
        (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)*GL2AFEWeight.weight χ j t x*
          GL2AFEWeight.weight χ k t y) (4*Real.pi*X) := by
  rw [value T hT χ j k hj hk x y hx hy hX,PlusBesselTransform.transform]
  have he (t : ℝ) : (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
      AFEWeightedLowPacket.packet T χ j x t*conj (AFEWeightedLowPacket.packet T χ k y t)=
      PlusBesselTransform.kernel (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)*
        GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) (4*Real.pi*X) t := by
    rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),AFEWeightedLowPacket.product T χ j k hy]
    unfold PlusBesselTransform.kernel
    ring
  simp_rw [he]
  ring

lemma plus_integrable {X : ℝ} (hX : 0<X) : Integrable
    (PlusBesselTransform.kernel (fun t : ℝ => SpectralTest.lowTest T (t:ℂ)*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) X) := by
  apply (spectral_integrable T hT χ j k hj hk x y hx hy hX).congr
  filter_upwards [] with t
  rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),AFEWeightedLowPacket.product T χ j k hy]
  unfold PlusBesselTransform.kernel
  ring

lemma physical_integrable {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand
      (OriginalKLAFEWeightedLow.seed T χ j x) (OriginalKLAFEWeightedLow.seed T χ k y) X))
        ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  rw [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,
    OriginalKLAFEWeightedLow.seed_eq T hT χ k hk y hy]
  exact UniversalLogKernelCoordinates.integrable _ _ hX

lemma tendsto_value {X : ℝ} (hX : 0<X) :
    Tendsto (fun n : ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation n (OriginalKLAFEWeightedLow.seed T χ j x))
      (PositiveSeedApproximation.approximation n (OriginalKLAFEWeightedLow.seed T χ k y)) X) atTop
      (𝓝 (CommonSeedUniversalKernel.value (OriginalKLAFEWeightedLow.seed T χ j x)
        (OriginalKLAFEWeightedLow.seed T χ k y) X)) :=
  UniversalKernelCutoffLimit.tendsto_value (OriginalKLAFEWeightedLow.measurable_seed T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.measurable_seed T hT χ k hk y hy) hX
    (physical_integrable T hT χ j k hj hk x y hx hy hX)

end DirichletWeylBound.AFEWeightedLowPlusKernel
