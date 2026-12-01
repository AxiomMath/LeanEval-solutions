module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalMeanLaplacianPairing
open Complex UpperHalfPlane MeasureTheory CompactEuclideanGreen
open HorizontalMeanPartition HorizontalMeanPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff

/-- Exact cancellation of the hyperbolic density by the absorbed y² factor. -/
theorem weight_heightSq (η : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    weight (heightSq η) y = η y := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [weight, heightSq, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

/-- Literal Laplacian decomposition into two genuine smooth compact tensors. -/
theorem lap_tensor_eq {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (z : ℍ) :
    hypLap (HorizontalMeanSeed.tensor η) z =
      -HorizontalSecondSeed.tensor (heightSq η) z -
        HorizontalMeanSeed.tensor (heightSq (deriv (deriv η))) z := by
  rw [HorizontalMeanSeed.hypLap_tensor hη _ z.im_pos]
  dsimp [HorizontalSecondSeed.tensor, HorizontalMeanSeed.tensor, heightSq]
  ring

/-- Horizontal cancellation leaves precisely the vertical second derivative of the test,
paired against the genuine mean; every split integral is justified explicitly. -/
theorem integral_lap_tensor (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (F : ℍ → ℂ)
    (hF : ∀ y > (0:ℝ), Function.Periodic (fun x => F (ofComplex (⟨x,y⟩:ℂ))) 1)
    (hiX : Integrable (fun z : ℍ => HorizontalSecondSeed.tensor (heightSq η) z * conj (F z)))
    (hiY : Integrable (fun z : ℍ =>
      HorizontalMeanSeed.tensor (heightSq (deriv (deriv η))) z * conj (F z))) :
    (∫ z : ℍ, hypLap (HorizontalMeanSeed.tensor η) z * conj (F z)) =
      -(∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * mean F y) := by
  have he : (fun z : ℍ => hypLap (HorizontalMeanSeed.tensor η) z * conj (F z)) =
      fun z : ℍ => -(HorizontalSecondSeed.tensor (heightSq η) z * conj (F z)) -
        HorizontalMeanSeed.tensor (heightSq (deriv (deriv η))) z * conj (F z) := by
    funext z
    rw [lap_tensor_eq hη z]
    ring
  have hiXN : Integrable (fun z : ℍ => -(HorizontalSecondSeed.tensor (heightSq η) z * conj (F z))) := hiX.neg
  rw [he, integral_sub hiXN hiY, integral_neg, integral_secondTensor _ F hF hiX,
    integral_tensor _ F hF hiY, neg_zero, zero_sub]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [weight_heightSq _ hy]

end DirichletWeylBound.HorizontalMeanLaplacianPairing
