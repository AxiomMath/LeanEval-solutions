module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCenteredJetGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfIntegralJetDecay
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaPrincipalDomain TernaryThetaDomainPairing

/-- Arbitrary inverse-power target bounds for each literal original-domain mixed integral.
Only the actual zero-vector contribution is canceled by the original mean-zero source. -/
lemma bound (odd : Bool) (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R]
    (r : Residues M R) (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hFi : IntegrableOn (fun z => star (F z)) (domain D))
    (hmean : (∫ z in domain D, star (F z)) = 0)
    {δ : ℝ} (hδ : 0 < δ) (j k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, δ ≤ p.2 →
      p.2^n * ‖TernaryThetaHalfIntegralJets.integralJet odd D M R r F j k p‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := TernaryThetaCenteredJetGrowth.source_pair_bound odd M R r D F hF hd hδ j k n
  refine ⟨B*(volume (domain D)).toReal,by positivity,?_⟩
  intro p hp
  rw [←TernaryThetaCenteredJets.integral_eq odd M R r D F hF hd hFi hmean j k (hδ.trans_le hp)]
  have h := norm_setIntegral_le_of_norm_le_const (volume_lt_top D)
    (f := fun z => ((p.2^n : ℝ) : ℂ)*(star (F z)*TernaryThetaCenteredJets.sum odd M R r z j k p))
    (C := B) (fun z hz => by
      simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (hδ.trans_le hp).le n)] using hb z hz p hp)
  rw [integral_const_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (hδ.trans_le hp).le n)] at h
  exact h

end DirichletWeylBound.TernaryThetaHalfIntegralJetDecay
