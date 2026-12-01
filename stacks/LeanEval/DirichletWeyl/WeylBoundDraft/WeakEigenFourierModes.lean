module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalSeedEigenEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEigenFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRegularFourierModes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenFourierModes
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicLaplacian CompactEuclideanGreen CuspScaling CuspNebentypus
open CuspFourierPhase CuspFourierPartition CuspFourierPairing CuspFourierLaplacianPairing
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed CuspFourierMode
open CuspFourierConjugation OriginalEigenFourierModes OriginalRegularFourierModes CompactPositiveTest
open OriginalEigenFourierConjugate
open scoped ComplexConjugate ContDiff ENNReal
variable {q : ℕ} [NeZero q]

theorem weak_equation (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y *
      conjugateMode n (fun z => representative χ f (scaling q σ • z)) y) +
    (frequency n ^ 2) * (∫ y in Set.Ioi (0:ℝ), η y *
      conjugateMode n (fun z => representative χ f (scaling q σ • z)) y) +
    (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y *
      conjugateMode n (fun z => representative χ f (scaling q σ • z)) y) = 0 := by
  let F : ℍ → ℂ := fun z => representative χ f (scaling q σ • z)
  have hF := OriginalCuspMeanEquation.representative_periodic χ f σ hs
  have hi := tensor_integrable χ f σ (amplitude n) η (compact_amplitude n) hc hp
    (smooth_amplitude n) hη
  obtain ⟨hsc,hsp⟩ := heightSq_support hc hp
  have hiX := tensor_integrable χ f σ (deriv (deriv (amplitude n))) (heightSq η)
    (compact_amplitude n).deriv.deriv hsc hsp
    (vertical_second_smooth (smooth_amplitude n)) (heightSq_smooth hη)
  obtain ⟨hdc,hdp⟩ := vertical_second_support hc hp
  obtain ⟨hdsq,hdsqp⟩ := heightSq_support hdc hdp
  have hiY := tensor_integrable χ f σ (amplitude n) (heightSq (deriv (deriv η)))
    (compact_amplitude n) hdsq hdsqp (smooth_amplitude n)
    (heightSq_smooth (vertical_second_smooth hη))
  have h := ClassicalSeedEigenEquation.cusp χ f lam hw σ
    (CuspFourierTensor.seed (amplitude n) η (compact_amplitude n) hc hp (smooth_amplitude n) hη)
  change (∫ z : ℍ, hypLap (CuspFourierTensor.tensor (amplitude n) η) z * conj (F z)) =
    (lam : ℂ) * ∫ z : ℍ, CuspFourierTensor.tensor (amplitude n) η z * conj (F z) at h
  rw [integral_lap_tensor n η hη F hF hiX hiY,
    CuspFourierPairing.integral_tensor _ _ n 1 F hF
      (fun x hx => by simpa using amplitude_add_one n ⟨hx.1.le,hx.2.le⟩)
      ((subset_tsupport _).trans (support_amplitude n)) hi, one_mul] at h
  linear_combination -h

theorem three_term (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * mode χ f σ n y) +
      (frequency n ^ 2) * (∫ y in Set.Ioi (0:ℝ), η y * mode χ f σ n y) +
      (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y * mode χ f σ n y) = 0 := by
  obtain ⟨hcc,hcp⟩ := conj_support hc hp
  have h := congrArg conj (WeakEigenFourierModes.weak_equation χ f lam hw σ hs n
    (fun y => conj (η y)) hcc hcp (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hη))
  simp only [second_conj, conjugateMode_eq, frequency_sq, weight,
    map_add, map_mul, map_neg, map_pow, map_ofNat, conj_ofReal, map_intCast,
    map_zero, ← integral_conj, conj_conj] at h ⊢
  exact h

theorem weak_bessel (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), mode χ f σ n y * deriv (deriv η) y) +
      (∫ y in Set.Ioi (0:ℝ), (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) *
        mode χ f σ n y * η y)) = 0 := by
  have h := WeakEigenFourierModes.three_term χ f lam hw σ hs n η hc hp hη
  have hiw := (OriginalFourierTestIntegrability.weighted χ f σ hs n η hc hp hη).const_mul (lam : ℂ)
  have hip := (OriginalFourierTestIntegrability.plain χ f σ hs n η hc hp hη).const_mul (frequency n ^ 2)
  have heq := integral_add hiw hip
  have hpote : (fun y => (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) *
      mode χ f σ n y * η y)) = fun y => (lam : ℂ) * (weight η y * mode χ f σ n y) +
        frequency n ^ 2 * (η y * mode χ f σ n y) :=
    funext (potential_identity lam n η _)
  rw [hpote, heq, integral_const_mul, integral_const_mul]
  have hcomm : (∫ y in Set.Ioi (0:ℝ), mode χ f σ n y * deriv (deriv η) y) =
      ∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * mode χ f σ n y := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
  rw [hcomm]
  linear_combination h

theorem weak_real (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℝ) (hη : Good η) :
    (∫ y, deriv (deriv η) y • mode χ f σ n y) =
      ∫ y, η y • (potential lam n y * mode χ f σ n y) := by
  have ht : tsupport (fun y => (η y : ℂ)) = tsupport η := by
    change closure {x | (η x : ℂ) ≠ 0} = closure {x | η x ≠ 0}
    congr 1
    ext x
    simp
  have hc : HasCompactSupport (fun y => (η y : ℂ)) := by
    change IsCompact (tsupport (fun y => (η y : ℂ)))
    rw [ht]
    exact hη.2.1
  have h := WeakEigenFourierModes.weak_bessel χ f lam hw σ hs n
    (fun y => (η y : ℂ)) hc (ht ▸ hη.2.2) (Complex.ofRealCLM.contDiff.comp hη.1)
  rw [OriginalMeanClassification.real_second η hη.1] at h
  have h1 : (fun y => mode χ f σ n y * ((deriv (deriv η) y : ℝ) : ℂ)) =
      fun y => deriv (deriv η) y • mode χ f σ n y := by
    funext y
    simp only [Complex.real_smul, mul_comm]
  have h2 : (fun y => ((lam/y^2-4*Real.pi^2*(n:ℝ)^2:ℝ):ℂ) *
      mode χ f σ n y * (η y : ℂ)) =
      fun y => -(η y • (potential lam n y * mode χ f σ n y)) := by
    funext y
    simp only [potential, Complex.real_smul]
    push_cast
    ring
  rw [h1,h2,integral_neg] at h
  have hd := PrimitiveWeakEquation.derivative_good (PrimitiveWeakEquation.derivative_good hη)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hd.2.2 hm)), zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hη.2.2 hm)), zero_smul])] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

end DirichletWeylBound.WeakEigenFourierModes
