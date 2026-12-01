module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDoubleIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteThetaAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteVectorPetersson
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineVectorInverse

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedAdjoint
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedKernelDifferential
open HalfPlaneRapidDecay

lemma integrable_double (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : Continuous F) (hdF : AllCuspDecay F)
    (G : Residues (width N) (period N) → ℍ → ℂ)
    (hG : ∀ r, Continuous (G r)) (hdG : ∀ r, Rapid (G r)) :
    Integrable (FiniteThetaAdjoint.double (RapidPeterssonPairing.weight odd) (kernel odd N) F G)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N))) := by
  have he : FiniteThetaAdjoint.double (RapidPeterssonPairing.weight odd) (kernel odd N) F G =
      fun p => ∑ r, TernaryThetaAffineProjectedDoubleIntegral.density odd N r F (G r) p := by
    funext p
    simp only [FiniteThetaAdjoint.double,TernaryThetaAffineProjectedDoubleIntegral.density,Finset.mul_sum,mul_assoc]
  rw [he]
  exact integrable_finsetSum _ (fun r _ =>
    TernaryThetaAffineProjectedDoubleIntegral.integrable_density odd N r F (G r) hF hdF (hG r) (hdG r))

lemma even_adjoint (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hdF : AllCuspDecay F)
    (G : Residues (width N) (period N) → ℍ → ℂ)
    (hG : ∀ r, Continuous (G r)) (hdG : ∀ r, Rapid (G r)) :
    FiniteVectorPetersson.pair false (TernaryThetaAffineProjectedLifts.even N F) G =
      (coveringDegree N:ℂ)⁻¹ * ∫ z in domain N, star (F z)*AffineVectorInverse.even N G z := by
  have hi := integrable_double false N F hF hdF G hG hdG
  rw [show RapidPeterssonPairing.weight false = AffineCompactAdjoint.evenWeight from by
    funext τ; simp [RapidPeterssonPairing.weight,AffineCompactAdjoint.evenWeight],
    show kernel false N = TernaryThetaAffineProjectedKernels.even N from rfl] at hi
  have h := FiniteThetaAdjoint.adjoint N (coveringDegree N:ℂ)⁻¹
    (AffineCompactAdjoint.evenWeight) (TernaryThetaAffineProjectedKernels.even N) F G
    (fun r τ => TernaryThetaAffineProjectedLifts.even_integrable N F hF hdF r τ) hi
  simpa only [FiniteVectorPetersson.pair,TernaryThetaAffineProjectedLifts.even,
    AffineVectorInverse.even,RapidPeterssonPairing.weight,AffineCompactAdjoint.evenWeight,
    Bool.false_eq_true,↓reduceIte,one_div] using h

lemma even_source_integrable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hdF : AllCuspDecay F)
    (G : Residues (width N) (period N) → ℍ → ℂ)
    (hG : ∀ r, Continuous (G r)) (hdG : ∀ r, Rapid (G r)) :
    IntegrableOn (fun z => star (F z)*AffineVectorInverse.even N G z) (domain N) := by
  have hi := integrable_double false N F hF hdF G hG hdG
  rw [show RapidPeterssonPairing.weight false = AffineCompactAdjoint.evenWeight from by
    funext τ; simp [RapidPeterssonPairing.weight,AffineCompactAdjoint.evenWeight],
    show kernel false N = TernaryThetaAffineProjectedKernels.even N from rfl] at hi
  exact FiniteThetaAdjoint.integrable_source_adjoint N AffineCompactAdjoint.evenWeight
    (TernaryThetaAffineProjectedKernels.even N) F G hi

lemma odd_adjoint (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hdF : AllCuspDecay F)
    (G : Residues (width N) (period N) → ℍ → ℂ)
    (hG : ∀ r, Continuous (G r)) (hdG : ∀ r, Rapid (G r)) :
    FiniteVectorPetersson.pair true (TernaryThetaAffineProjectedLifts.odd N F) G =
      (coveringDegree N:ℂ)⁻¹ * ∫ z in domain N, star (F z)*AffineVectorInverse.odd N G z := by
  have hi := integrable_double true N F hF hdF G hG hdG
  rw [show RapidPeterssonPairing.weight true = AffineCompactAdjoint.oddWeight from by
    funext τ; simp [RapidPeterssonPairing.weight,AffineCompactAdjoint.oddWeight],
    show kernel true N = TernaryThetaAffineProjectedKernels.odd N from rfl] at hi
  have h := FiniteThetaAdjoint.adjoint N (coveringDegree N:ℂ)⁻¹
    (AffineCompactAdjoint.oddWeight) (TernaryThetaAffineProjectedKernels.odd N) F G
    (fun r τ => TernaryThetaAffineProjectedLifts.odd_integrable N F hF hdF r τ) hi
  simpa only [FiniteVectorPetersson.pair,TernaryThetaAffineProjectedLifts.odd,
    AffineVectorInverse.odd,RapidPeterssonPairing.weight,AffineCompactAdjoint.oddWeight,
    Bool.false_eq_true,↓reduceIte,one_div] using h

lemma odd_source_integrable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hdF : AllCuspDecay F)
    (G : Residues (width N) (period N) → ℍ → ℂ)
    (hG : ∀ r, Continuous (G r)) (hdG : ∀ r, Rapid (G r)) :
    IntegrableOn (fun z => star (F z)*AffineVectorInverse.odd N G z) (domain N) := by
  have hi := integrable_double true N F hF hdF G hG hdG
  rw [show RapidPeterssonPairing.weight true = AffineCompactAdjoint.oddWeight from by
    funext τ; simp [RapidPeterssonPairing.weight,AffineCompactAdjoint.oddWeight],
    show kernel true N = TernaryThetaAffineProjectedKernels.odd N from rfl] at hi
  exact FiniteThetaAdjoint.integrable_source_adjoint N AffineCompactAdjoint.oddWeight
    (TernaryThetaAffineProjectedKernels.odd N) F G hi

end DirichletWeylBound.TernaryThetaAffineProjectedAdjoint
