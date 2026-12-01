module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfComponentLift
open UpperHalfPlane MeasureTheory TernaryThetaRectangularDiscriminant TernaryThetaPrincipalDomain
open TernaryThetaHalfComponentIntegrability TernaryThetaDomainPairing
open TernaryThetaFourierInversion TernaryThetaRectangularVectorPhase

/-- Actual odd refined component integral, with original domain/cover parameter D independent of M,R. -/
def odd (D M R : ℕ) (F : ℍ→ℂ) (r : Residues M R) (τ : ℍ) : ℂ :=
  (coveringDegree D:ℂ)⁻¹*∫z in domain D,star (F z)*oddKernel M R r z τ

def even (D M R : ℕ) (F : ℍ→ℂ) (r : Residues M R) (τ : ℍ) : ℂ :=
  (coveringDegree D:ℂ)⁻¹*∫z in domain D,star (F z)*evenKernel M R r z τ

lemma continuous_odd (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) :
    Continuous (odd D M R F r) :=
  continuous_const.mul (ThetaPolynomialDomainPairing.continuous_integral D F _ hF
    (continuous_oddKernel M R r) (odd_growth M R r) hd)

lemma continuous_even (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) :
    Continuous (even D M R F r) :=
  continuous_const.mul (ThetaPolynomialDomainPairing.continuous_integral D F _ hF
    (continuous_evenKernel M R r) (even_growth M R r) hd)

lemma odd_pairing_S (M R : ℕ) [NeZero M] [NeZero R] (F : ℍ→ℂ)
    (r : Residues M R) (z τ : ℍ) :
    star (F z)*oddKernel M R r z (inverted τ)=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor M R τ*
        ∑s : Residues M R,sPhase M R r s*(star (F z)*oddKernel M R s z τ) := by
  unfold oddKernel
  rw [TernaryThetaRectangularVectorPoisson.normalized_S,mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma even_pairing_S (M R : ℕ) [NeZero M] [NeZero R] (F : ℍ→ℂ)
    (r : Residues M R) (z τ : ℍ) :
    star (F z)*evenKernel M R r z (inverted τ)=
      TernaryThetaRectangularEvenPoisson.normalizedSFactor M R τ*
        ∑s : Residues M R,sPhase M R r s*(star (F z)*evenKernel M R s z τ) := by
  unfold evenKernel
  rw [TernaryThetaRectangularEvenPoisson.normalized_S,mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Genuine finite integral exchange using each actual original-domain odd component. -/
lemma odd_S (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) (τ : ℍ) :
    odd D M R F r (inverted τ)=TernaryThetaRectangularVectorPoisson.normalizedSFactor M R τ*
      ∑s : Residues M R,sPhase M R r s*odd D M R F s τ := by
  unfold odd
  simp_rw [odd_pairing_S]
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · intro s _
    exact (integrable_odd D M R F hF hd s τ).const_mul _

lemma even_S (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues M R) (τ : ℍ) :
    even D M R F r (inverted τ)=TernaryThetaRectangularEvenPoisson.normalizedSFactor M R τ*
      ∑s : Residues M R,sPhase M R r s*even D M R F s τ := by
  unfold even
  simp_rw [even_pairing_S]
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  · intro s _
    exact (integrable_even D M R F hF hd s τ).const_mul _

end DirichletWeylBound.TernaryThetaHalfComponentLift
