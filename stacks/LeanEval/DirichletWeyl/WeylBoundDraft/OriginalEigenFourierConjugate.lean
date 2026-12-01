module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEigenDistribution
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspMeanEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierLaplacianPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEigenFourierConjugate
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicLaplacian CompactEuclideanGreen CuspScaling CuspNebentypus
open CuspFourierPhase CuspFourierPartition CuspFourierPairing CuspFourierLaplacianPairing
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- Every compact smooth positive-height tensor pairing is actually integrable. -/
theorem tensor_integrable (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (a η : ℝ → ℂ)
    (hca : HasCompactSupport a) (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) (ha : ContDiff ℝ ∞ a) (hη : ContDiff ℝ ∞ η) :
    Integrable (fun z : ℍ => CuspFourierTensor.tensor a η z *
      conj (representative χ f (scaling q σ • z))) :=
  OriginalResolventCuspDistribution.seed_pair_integrable χ f σ
    (CuspFourierTensor.seed a η hca hc hp ha hη)

/-- The genuine positive-phase conjugate modes of original eigenvectors solve the weak Bessel equation. -/
theorem weak_equation (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y *
      conjugateMode n (fun z => representative χ u.val (scaling q σ • z)) y) +
    (frequency n ^ 2) * (∫ y in Set.Ioi (0:ℝ), η y *
      conjugateMode n (fun z => representative χ u.val (scaling q σ • z)) y) +
    (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y *
      conjugateMode n (fun z => representative χ u.val (scaling q σ • z)) y) = 0 := by
  let F : ℍ → ℂ := fun z => representative χ u.val (scaling q σ • z)
  have hF := OriginalCuspMeanEquation.representative_periodic χ u.val σ hs
  have hi := tensor_integrable χ u.val σ (amplitude n) η (compact_amplitude n) hc hp
    (smooth_amplitude n) hη
  obtain ⟨hsc,hsp⟩ := heightSq_support hc hp
  have hiX := tensor_integrable χ u.val σ (deriv (deriv (amplitude n))) (heightSq η)
    (compact_amplitude n).deriv.deriv hsc hsp
    (vertical_second_smooth (smooth_amplitude n)) (heightSq_smooth hη)
  obtain ⟨hdc,hdp⟩ := vertical_second_support hc hp
  obtain ⟨hdsq,hdsqp⟩ := heightSq_support hdc hdp
  have hiY := tensor_integrable χ u.val σ (amplitude n) (heightSq (deriv (deriv η)))
    (compact_amplitude n) hdsq hdsqp (smooth_amplitude n)
    (heightSq_smooth (vertical_second_smooth hη))
  have h := OriginalEigenDistribution.cusp_weak_equation χ u lam he σ
    (CuspFourierTensor.seed (amplitude n) η (compact_amplitude n) hc hp (smooth_amplitude n) hη)
  change (∫ z : ℍ, hypLap (CuspFourierTensor.tensor (amplitude n) η) z * conj (F z)) =
    (lam : ℂ) * ∫ z : ℍ, CuspFourierTensor.tensor (amplitude n) η z * conj (F z) at h
  rw [integral_lap_tensor n η hη F hF hiX hiY,
    CuspFourierPairing.integral_tensor _ _ n 1 F hF
      (fun x hx => by simpa using amplitude_add_one n ⟨hx.1.le,hx.2.le⟩)
      ((subset_tsupport _).trans (support_amplitude n)) hi, one_mul] at h
  linear_combination -h

end DirichletWeylBound.OriginalEigenFourierConjugate
