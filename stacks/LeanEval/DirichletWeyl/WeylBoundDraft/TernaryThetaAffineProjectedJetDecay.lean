module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfIntegralJetDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationRapidBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedJetDecay
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing TernaryThetaAffineProjectedRegularity

lemma bound (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hFi : IntegrableOn (fun z => star (F z)) (domain N))
    (hmean : (∫ z in domain N, star (F z)) = 0)
    (r : Residues (width N) (period N)) {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ ×ℝ, δ ≤ p.2 → p.2^n * ‖liftJet odd N F r j k p‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := FinitePermutationRapidBounds.weighted_bound (image N)
    (fun s p => TernaryThetaHalfIntegralJets.integralJet odd N (width N) (period N) s F j k p)
    (fun p : ℝ ×ℝ => p.2^n) {p : ℝ ×ℝ | δ ≤ p.2}
    (fun p hp => pow_nonneg (hδ.trans_le hp).le n)
    (fun s => TernaryThetaHalfIntegralJetDecay.bound odd N (width N) (period N) s F hF hd hFi hmean hδ j k n) r
  refine ⟨‖(coveringDegree N : ℂ)⁻¹‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
  intro p hp
  rw [liftJet,norm_mul,mul_left_comm (p.2^n)]
  exact mul_le_mul_of_nonneg_left (hb p hp) (norm_nonneg _)

end DirichletWeylBound.TernaryThetaAffineProjectedJetDecay
