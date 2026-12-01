module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEigenFourierConjugate
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierConjugation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFourierTestIntegrability
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspScaling CuspNebentypus
open CuspFourierPartition CuspFourierMode CuspFourierPairing CuspFourierConjugation
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- Conjugating the actual extracted pairing recovers the negative-phase mode pairing. -/
theorem conj_weight_pair (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) (η : ℝ → ℂ) (y : ℝ) :
    conj (weight (fun y => conj (η y)) y *
      conjugateMode n (fun z => representative χ f (scaling q σ • z)) y) =
      weight η y * mode χ f σ n y := by
  rw [conjugateMode_eq]
  simp only [weight, map_mul, conj_ofReal, conj_conj]

/-- Actual weighted test-mode integrability, derived from the genuine original compact seed. -/
theorem weighted (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    IntegrableOn (fun y => weight η y * mode χ f σ n y) (Set.Ioi (0:ℝ)) := by
  obtain ⟨hcc,hcp⟩ := conj_support hc hp
  have hi := OriginalEigenFourierConjugate.tensor_integrable χ f σ (amplitude n)
    (fun y => conj (η y)) (compact_amplitude n) hcc hcp (smooth_amplitude n) (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hη)
  have hw := integrable_weight_mode _ n _
    (OriginalCuspMeanEquation.representative_periodic χ f σ hs) hi
  exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hw).congr
    (Filter.Eventually.of_forall (conj_weight_pair χ f σ n η))

/-- Actual unweighted test-mode integrability follows by absorbing y² into the compact seed. -/
theorem plain (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (n : ℤ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    IntegrableOn (fun y => η y * mode χ f σ n y) (Set.Ioi (0:ℝ)) := by
  obtain ⟨hsc,hsp⟩ := heightSq_support hc hp
  apply (weighted χ f σ hs n (heightSq η) hsc hsp (heightSq_smooth hη)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [weight_heightSq _ hy]

end DirichletWeylBound.OriginalFourierTestIntegrability
