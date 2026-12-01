module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortCanonical
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogSchwartzMinusIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortKernels
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

variable {q : ℕ} (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (hj : 1≤j) (hk : 1≤k) (x y : ℝ) (hx : 0<x) (hy : 0<y)

lemma energy : IntegrableOn (fun u : ℝ =>
    ‖LogSchwartzSeed.seed (AFEWeightedShortSchwartz.scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj x hx) u‖^2/u^2) (Ioi 0) := by
  rw [←AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT]
  exact (AFEWeightedShortCanonical.original_isometry T Δ hΔ hT χ j hj x hx).1

include hΔ hT hj hx in
lemma measurable_seed : Measurable (OriginalKLAFEWeightedShort.seed T Δ χ j x) := by
  rw [AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT]
  exact LogSchwartzSeed.measurable (AFEWeightedShortSchwartz.scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj x hx).continuous.measurable

include hΔ hT hj hk hx hy
/-- Literal mixed original transform formula for the two actual AFE-weighted seeds. -/
theorem value {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAFEWeightedShort.seed T Δ χ j x)
      (OriginalKLAFEWeightedShort.seed T Δ χ k y) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        AFEWeightedShortPacket.packet T Δ χ j x t*conj (AFEWeightedShortPacket.packet T Δ χ k y t) := by
  have h := SchwartzCommonSeedBesselIdentity.value _ _ (energy T Δ hΔ hT χ j hj x hx)
    (energy T Δ hΔ hT χ k hk y hy) hX
  simpa only [←AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    ←AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ j hj x hx hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ k hk y hy hΔ hT] using h

lemma spectral_integrable {X : ℝ} (hX : 0<X) : Integrable (fun t : ℝ =>
    (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) X*AFEWeightedShortPacket.packet T Δ χ j x t*
      conj (AFEWeightedShortPacket.packet T Δ χ k y t)) := by
  have h := SchwartzCommonSeedBesselIdentity.integrable _ _ (energy T Δ hΔ hT χ j hj x hx)
    (energy T Δ hΔ hT χ k hk y hy) hX
  simpa only [←AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    ←AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ j hj x hx hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ k hk y hy hΔ hT] using h

/-- Genuine spectral-parameter-dependent product weight inside the plus transform. -/
theorem plus_transform {X : ℝ} (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAFEWeightedShort.seed T Δ χ j x)
      (OriginalKLAFEWeightedShort.seed T Δ χ k y) X=
      ((X:ℂ)/(Real.pi:ℂ))*PlusBesselTransform.transform
        (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)*GL2AFEWeight.weight χ j t x*
          GL2AFEWeight.weight χ k t y) (4*Real.pi*X) := by
  rw [value T Δ hΔ hT χ j k hj hk x y hx hy hX,PlusBesselTransform.transform]
  have he (t : ℝ) : (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
      AFEWeightedShortPacket.packet T Δ χ j x t*conj (AFEWeightedShortPacket.packet T Δ χ k y t)=
      PlusBesselTransform.kernel (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)*
        GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) (4*Real.pi*X) t := by
    rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),AFEWeightedShortPacket.product T Δ χ j k hy]
    unfold PlusBesselTransform.kernel
    ring
  simp_rw [he]
  ring

lemma plus_integrable {X : ℝ} (hX : 0<X) : Integrable
    (PlusBesselTransform.kernel (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) X) := by
  apply (spectral_integrable T Δ hΔ hT χ j k hj hk x y hx hy hX).congr
  filter_upwards [] with t
  rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),AFEWeightedShortPacket.product T Δ χ j k hy]
  unfold PlusBesselTransform.kernel
  ring

lemma physical_integrable {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand
      (OriginalKLAFEWeightedShort.seed T Δ χ j x) (OriginalKLAFEWeightedShort.seed T Δ χ k y) X))
        ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  rw [AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT]
  exact UniversalLogKernelCoordinates.integrable _ _ hX

lemma tendsto_value {X : ℝ} (hX : 0<X) :
    Tendsto (fun n : ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation n (OriginalKLAFEWeightedShort.seed T Δ χ j x))
      (PositiveSeedApproximation.approximation n (OriginalKLAFEWeightedShort.seed T Δ χ k y)) X) atTop
      (𝓝 (CommonSeedUniversalKernel.value (OriginalKLAFEWeightedShort.seed T Δ χ j x)
        (OriginalKLAFEWeightedShort.seed T Δ χ k y) X)) :=
  UniversalKernelCutoffLimit.tendsto_value (measurable_seed T Δ hΔ hT χ j hj x hx)
    (measurable_seed T Δ hΔ hT χ k hk y hy) hX
    (physical_integrable T Δ hΔ hT χ j k hj hk x y hx hy hX)

include hΔ hT hj hk hx hy
lemma raw_integrable {X : ℝ} (hX : 0<X) : Integrable
    (CommonSeedMinusBesselConsumer.integrand (OriginalKLAFEWeightedShort.seed T Δ χ j x)
      (OriginalKLAFEWeightedShort.seed T Δ χ k y) X) := by
  rw [AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT]
  exact LogSchwartzMinusIdentity.integrable _ _ (energy T Δ hΔ hT χ j hj x hx)
    (energy T Δ hΔ hT χ k hk y hy) hX

lemma normalization (t : ℝ) :
    (Real.cosh (Real.pi*t):ℂ)*OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedShort.seed T Δ χ j x)*
      conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedShort.seed T Δ χ k y))=
      AdmissibleShortTest.test T Δ (t:ℂ)*GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y := by
  rw [OriginalKLAFEWeightedShort.real_transform χ j hj x hx hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ k hk y hy hΔ hT,mul_assoc,AFEWeightedShortPacket.product T Δ χ j k hy]
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne')]

/-- Exact mixed opposite kernel with the true two AFE weights left inside the spectral test. -/
theorem minus_transform {X : ℝ} (hX : 0<X) :
    CommonSeedMinusKernel.value (OriginalKLAFEWeightedShort.seed T Δ χ j x)
      (OriginalKLAFEWeightedShort.seed T Δ χ k y) X=
      (2*(X:ℂ)/(Real.pi:ℂ))*MinusBesselTransform.transform
        (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)*GL2AFEWeight.weight χ j t x*
          GL2AFEWeight.weight χ k t y) (4*Real.pi*X) := by
  have h := LogSchwartzMinusIdentity.minus_transform _ _ (energy T Δ hΔ hT χ j hj x hx)
    (energy T Δ hΔ hT χ k hk y hy) hX
  rw [←AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    ←AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT] at h
  simpa only [normalization T Δ hΔ hT χ j k hj hk x y hx hy] using h

lemma minus_spectral_integrable {X : ℝ} (hX : 0<X) : Integrable
    (MinusBesselTransform.integrand (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)*
      GL2AFEWeight.weight χ j t x*GL2AFEWeight.weight χ k t y) (4*Real.pi*X)) := by
  apply (raw_integrable T Δ hΔ hT χ j k hj hk x y hx hy hX).congr
  filter_upwards [] with t
  have hn := normalization T Δ hΔ hT χ j k hj hk x y hx hy t
  unfold CommonSeedMinusBesselConsumer.integrand MinusBesselTransform.integrand
  dsimp only
  rw [←hn]
  ring

lemma minus_physical_integrable {X : ℝ} (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedMinusKernel.integrand
      (OriginalKLAFEWeightedShort.seed T Δ χ j x) (OriginalKLAFEWeightedShort.seed T Δ χ k y) X))
        ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  rw [AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT,
    AFEWeightedShortSchwartz.original_seed χ k hk y hy hΔ hT]
  exact LogSchwartzMinusIdentity.physical_integrable _ _ hX

end DirichletWeylBound.AFEWeightedShortKernels
