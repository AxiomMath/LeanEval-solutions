module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFourierTestIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEigenFourierModes
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicLaplacian CuspScaling CuspNebentypus
open CuspFourierPhase CuspFourierMode CuspFourierPairing CuspFourierConjugation
open HorizontalMeanPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff ENNReal
variable {q : ℕ} [NeZero q]

/-- The exact original negative-phase mode satisfies the conjugated three-term weak identity. -/
theorem three_term (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * mode χ u.val σ n y) +
      (frequency n ^ 2) * (∫ y in Set.Ioi (0:ℝ), η y * mode χ u.val σ n y) +
      (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y * mode χ u.val σ n y) = 0 := by
  obtain ⟨hcc,hcp⟩ := conj_support hc hp
  have h := congrArg conj (OriginalEigenFourierConjugate.weak_equation χ u lam he σ hs n
    (fun y => conj (η y)) hcc hcp (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hη))
  simp only [second_conj, conjugateMode_eq, frequency_sq, weight,
    map_add, map_mul, map_neg, map_pow, map_ofNat, conj_ofReal, map_intCast,
    map_zero, ← integral_conj, conj_conj] at h ⊢
  exact h

/-- Algebraic identification with the actual Bessel potential, retaining the negative-phase mode. -/
theorem potential_identity (lam : ℝ) (n : ℤ) (η m : ℝ → ℂ) (y : ℝ) :
    (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) * m y * η y) =
      (lam : ℂ) * (weight η y * m y) + frequency n ^ 2 * (η y * m y) := by
  rw [frequency_sq]
  unfold weight
  push_cast
  simp only [one_div, inv_pow]
  ring

/-- The actual potential pairing is integrable; the weak identity does not use a default integral. -/
theorem potential_integrable (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (lam : ℝ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    IntegrableOn (fun y => (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) *
      mode χ f σ n y * η y)) (Set.Ioi (0:ℝ)) := by
  have hiw := (OriginalFourierTestIntegrability.weighted χ f σ hs n η hc hp hη).const_mul (lam : ℂ)
  have hip := (OriginalFourierTestIntegrability.plain χ f σ hs n η hc hp hη).const_mul (frequency n ^ 2)
  exact (hiw.add hip).congr (Filter.Eventually.of_forall (fun y => (potential_identity lam n η _ y).symm))

/-- Genuine weak Bessel ODE for every integer Fourier mode of an ORIGINAL closed-domain eigenvector.
No smooth representative, mode equation, or Fourier expansion is assumed. -/
theorem weak_bessel (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (∫ y in Set.Ioi (0:ℝ), mode χ u.val σ n y * deriv (deriv η) y) +
      (∫ y in Set.Ioi (0:ℝ), (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) *
        mode χ u.val σ n y * η y)) = 0 := by
  have h := three_term χ u lam he σ hs n η hc hp hη
  have hiw := (OriginalFourierTestIntegrability.weighted χ u.val σ hs n η hc hp hη).const_mul (lam : ℂ)
  have hip := (OriginalFourierTestIntegrability.plain χ u.val σ hs n η hc hp hη).const_mul (frequency n ^ 2)
  have heq := integral_add hiw hip
  have hpote : (fun y => (((lam/y^2 - 4*Real.pi^2*(n:ℝ)^2 : ℝ) : ℂ) *
      mode χ u.val σ n y * η y)) = fun y => (lam : ℂ) * (weight η y * mode χ u.val σ n y) +
        frequency n ^ 2 * (η y * mode χ u.val σ n y) :=
    funext (potential_identity lam n η _)
  rw [hpote, heq, integral_const_mul, integral_const_mul]
  have hcomm : (∫ y in Set.Ioi (0:ℝ), mode χ u.val σ n y * deriv (deriv η) y) =
      ∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y * mode χ u.val σ n y := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
  rw [hcomm]
  linear_combination h

end DirichletWeylBound.OriginalEigenFourierModes
