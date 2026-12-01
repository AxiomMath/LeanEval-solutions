module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteRationalTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAllSplitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaFiniteRationalTransferPairing
open UpperHalfPlane MeasureTheory TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
open TernaryThetaRationalSplitConjugacy TernaryThetaRationalSplitGaussian
open TernaryThetaFiniteRationalTransfer TernaryThetaRamifiedOddOrbitPeriods
variable {q : ℕ} [NeZero q]

/-- Actual change of variables on one whole original orbit period. -/
lemma translated_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z)
    (w : Fiber (q*q) 0 1) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>χ (w.val 0:ZMod q)*star (F (real w • z))*baseOdd v z) ∧
      orbitPeriod χ 1 F v w=
        ∫z : ℍ,χ (w.val 0:ZMod q)*star (F (real w • z))*baseOdd v z := by
  obtain ⟨hi,he⟩ := TernaryThetaAllSplitPeriods.whole_period χ F hF hd hI w v hv
  have ht := (measure_preserving w).integrable_comp_of_integrable hi
  have hf : (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaRamifiedOddCoefficient.gaussian χ v w (real w • z))=
      fun z : ℍ=>χ (w.val 0:ZMod q)*star (F (real w • z))*baseOdd v z := by
    funext z
    rw [gaussian]
    ring
  constructor
  · change Integrable (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaRamifiedOddCoefficient.gaussian χ v w (real w • z)) at ht
    rwa [hf] at ht
  · rw [he,←(measure_preserving w).integral_comp (measurableEmbedding_const_smul (real w))
      (fun z : ℍ=>star (F z)*TernaryThetaRamifiedOddCoefficient.gaussian χ v w z),hf]

/-- Finite Fubini retains every original orbit and recovers the conjugated source weights. -/
lemma integrable_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (transfer χ F z)*baseOdd v z) := by
  simp_rw [star_transfer,Finset.sum_mul]
  exact integrable_finsetSum _ (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)

/-- The complete original odd norm-one coefficient is the actual rational-transfer pairing. -/
lemma coefficient (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaRamifiedOddLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∫z : ℍ,star (transfer χ F z)*baseOdd v z := by
  rw [TernaryThetaFiniteSplitOrbits.coefficient_finite_orbits χ F hF hd hI v hv]
  congr 1
  simp_rw [(translated_period χ F hF hd hI _ v hv).2,star_transfer,Finset.sum_mul]
  exact (integral_finsetSum Finset.univ
    (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)).symm

end DirichletWeylBound.TernaryThetaFiniteRationalTransferPairing
