module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorDomainPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorSource
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddVectorPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddVectorLift
open Matrix UpperHalfPlane TernaryThetaOddDiscriminant TernaryThetaOddVectorPairing
open TernaryThetaOddVectorDomain HyperbolicQuotient TernaryThetaOddVectorDomainPairing
open TernaryThetaOddVectorTranslation TernaryThetaOddVectorPoisson TernaryThetaOddVectorPhase
open TernaryThetaFourierInversion MeasureTheory CongruenceSubgroup
open TernaryThetaDomainPairing (AllCuspDecay)
open TernaryThetaOddVectorKernel
open TernaryThetaCosetTranslation (translate)
open scoped MatrixGroups

/-- Literal principal-domain theta lift, divided by the exact effective covering degree over Γ₀(N). -/
def lift (N : ℕ) (F : ℍ→ℂ) (r : Residues N) (τ : ℍ) : ℂ :=
  (coveringDegree N:ℂ)⁻¹*TernaryThetaOddVectorDomainPairing.integral N F r τ

lemma continuous_lift (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (r : Residues N) (hd : AllCuspDecay F) : Continuous (lift N F r) :=
  continuous_const.mul (continuous_integral N F hF r hd)

lemma pairing_translate (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues N) (z τ : ℍ) :
    pairing N F r z (translate τ)=tPhase N r*pairing N F r z τ := by
  rw [pairing,normalized_translate,pairing]
  ring

lemma pairing_S (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues N) (z τ : ℍ) :
    pairing N F r z (inverted τ)=normalizedSFactor N τ*
      ∑s : Residues N,sPhase N r s*pairing N F s z τ := by
  rw [pairing,normalized_S,mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  unfold pairing
  ring

lemma integral_translate (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues N) (τ : ℍ) :
    TernaryThetaOddVectorDomainPairing.integral N F r (translate τ)=
      tPhase N r*TernaryThetaOddVectorDomainPairing.integral N F r τ := by
  unfold TernaryThetaOddVectorDomainPairing.integral
  simp_rw [pairing_translate]
  exact integral_const_mul _ _

lemma integral_S (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (r : Residues N) (τ : ℍ) :
    TernaryThetaOddVectorDomainPairing.integral N F r (inverted τ)=normalizedSFactor N τ*
      ∑s : Residues N,sPhase N r s*TernaryThetaOddVectorDomainPairing.integral N F s τ := by
  unfold TernaryThetaOddVectorDomainPairing.integral
  simp_rw [pairing_S]
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro s _
    exact (integrable_pairing N F hF s hd τ).const_mul _

lemma lift_translate (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues N) (τ : ℍ) :
    lift N F r (translate τ)=tPhase N r*lift N F r τ := by
  rw [lift,integral_translate,lift]
  ring

lemma lift_S (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (r : Residues N) (τ : ℍ) :
    lift N F r (inverted τ)=normalizedSFactor N τ*
      ∑s : Residues N,sPhase N r s*lift N F s τ := by
  rw [lift,integral_S N F hF hd,mul_left_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  unfold lift
  ring

lemma pairing_invariant (N : ℕ) [NeZero N] (F : ℍ→ℂ)
    (hF : ∀g : Gamma0 N,∀z : ℍ,F (g.val • z)=F z) (r : Residues N) (τ : ℍ)
    (g : group N) (z : ℍ) : pairing N F r (g • z) τ=pairing N F r z τ := by
  obtain ⟨a,ha,he⟩ := g.property
  let ga : Gamma (18*N) := ⟨a,ha⟩
  have hg : g • z=a • z := by
    change g.val • z=effectiveProjection a • z
    rw [he]
  rw [hg,pairing,pairing]
  rw [TernaryThetaOddVectorSource.normalized_invariant ga r z τ]
  have hga : a∈Gamma0 N := (Gamma_mem.mp
    (TernaryThetaOddSourceLevel.gamma_reduce (dvd_mul_left N 18) ha)).2.2.1
  have hfa : F (a • z)=F z := hF ⟨a,hga⟩ z
  rw [hfa]

/-- The period is independent of every genuine fundamental domain for the principal group. -/
lemma integral_domain_independent (N : ℕ) [NeZero N] (F : ℍ→ℂ)
    (hF : ∀g : Gamma0 N,∀z : ℍ,F (g.val • z)=F z) (r : Residues N) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group N) D volume) :
    TernaryThetaOddVectorDomainPairing.integral N F r τ=∫z in D,pairing N F r z τ :=
  (fundamental N).setIntegral_eq hD (pairing_invariant N F hF r τ)

lemma integrable_domain (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F)
    (ha : ∀g : Gamma0 N,∀z : ℍ,F (g.val • z)=F z) (hd : AllCuspDecay F)
    (r : Residues N) (τ : ℍ) {D : Set ℍ} (hD : IsFundamentalDomain (group N) D volume) :
    Integrable (fun z => pairing N F r z τ) (volume.restrict D) := by
  exact (hD.integrableOn_iff (fundamental N) (pairing_invariant N F ha r τ)).mpr
    (integrable_pairing N F hF r hd τ)

end DirichletWeylBound.TernaryThetaOddVectorLift
