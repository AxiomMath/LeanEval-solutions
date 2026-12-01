module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierLaplacianPairing
open Complex UpperHalfPlane MeasureTheory CompactEuclideanGreen
open CuspFourierPhase CuspFourierPartition CuspFourierPairing
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff

/-- Literal decomposition into the two actual compact complex Fourier tensors. -/
theorem lap_tensor_eq (n : ℤ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (z : ℍ) :
    hypLap (CuspFourierTensor.tensor (amplitude n) η) z =
      -CuspFourierTensor.tensor (deriv (deriv (amplitude n))) (heightSq η) z -
        CuspFourierTensor.tensor (amplitude n) (heightSq (deriv (deriv η))) z := by
  rw [CuspFourierTensor.hypLap_tensor (smooth_amplitude n) hη _ z.im_pos]
  dsimp [CuspFourierTensor.tensor,heightSq]
  ring

theorem second_support (n : ℤ) :
    Function.support (deriv (deriv (amplitude n))) ⊆ Set.Icc (0:ℝ) 2 :=
  support_deriv_subset.trans (tsupport_deriv_subset.trans (support_amplitude n))

/-- The genuine Laplacian pairing produces the exact frequency-square and vertical terms. -/
theorem integral_lap_tensor (n : ℤ) (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (hiX : Integrable (fun z : ℍ =>
      CuspFourierTensor.tensor (deriv (deriv (amplitude n))) (heightSq η) z * conj (F z)))
    (hiY : Integrable (fun z : ℍ =>
      CuspFourierTensor.tensor (amplitude n) (heightSq (deriv (deriv η))) z * conj (F z))) :
    (∫ z : ℍ, hypLap (CuspFourierTensor.tensor (amplitude n) η) z * conj (F z)) =
      -(frequency n ^ 2) * (∫ y in Set.Ioi (0:ℝ), η y * conjugateMode n F y) -
        (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * conjugateMode n F y) := by
  have he : (fun z : ℍ => hypLap (CuspFourierTensor.tensor (amplitude n) η) z * conj (F z)) =
      fun z : ℍ => -(CuspFourierTensor.tensor (deriv (deriv (amplitude n)))
        (heightSq η) z * conj (F z)) -
        CuspFourierTensor.tensor (amplitude n) (heightSq (deriv (deriv η))) z * conj (F z) := by
    funext z
    rw [lap_tensor_eq n hη z]
    ring
  have hweight (v : ℝ → ℂ) :
      (∫ y in Set.Ioi (0:ℝ), weight (heightSq v) y * conjugateMode n F y) =
        ∫ y in Set.Ioi (0:ℝ), v y * conjugateMode n F y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [weight_heightSq _ hy]
  have hsub := integral_sub hiX.neg hiY
  simp only [Pi.neg_apply] at hsub
  rw [he, hsub, integral_neg,
    CuspFourierPairing.integral_tensor _ _ n (frequency n ^ 2) F hF
      (fun x hx => second_add_one n hx) (second_support n) hiX,
    CuspFourierPairing.integral_tensor _ _ n 1 F hF
      (fun x hx => by simpa using amplitude_add_one n ⟨hx.1.le,hx.2.le⟩)
      ((subset_tsupport _).trans (support_amplitude n)) hiY,
    one_mul, hweight, hweight, neg_mul]

end DirichletWeylBound.CuspFourierLaplacianPairing
