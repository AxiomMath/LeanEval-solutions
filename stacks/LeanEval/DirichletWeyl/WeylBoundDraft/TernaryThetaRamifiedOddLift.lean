module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddDomainPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddLift
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup HyperbolicQuotient
open TernaryThetaPrincipalDomain TernaryThetaRamifiedOddFinite TernaryThetaRamifiedOddPairing
open TernaryThetaRamifiedOddDomainPairing TernaryThetaRamifiedOddTranslation
open TernaryThetaDomainPairing (AllCuspDecay)
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ}

/-- Actual ramified χ-test source lift, with ORIGINAL principal cover and exact Γ₀(q²) degree. -/
def lift (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) : ℂ :=
  (coveringDegree (q*q):ℂ)⁻¹*TernaryThetaRamifiedOddDomainPairing.integral χ F τ

lemma continuous_lift [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) : Continuous (lift χ F) :=
  continuous_const.mul (continuous_integral χ F hF hd)

lemma pairing_translate (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    pairing χ F z (translate τ)=pairing χ F z τ := by
  rw [pairing,normalized_translate,pairing]

lemma lift_translate (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    lift χ F (translate τ)=lift χ F τ := by
  unfold lift TernaryThetaRamifiedOddDomainPairing.integral
  simp_rw [pairing_translate]

lemma pairing_invariant (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (τ : ℍ)
    (g : group (q*q)) (z : ℍ) : pairing χ F (g • z) τ=pairing χ F z τ := by
  obtain ⟨a,hA,hE⟩ := g.property
  have hga : a∈Gamma0 (q*q) := (Gamma_mem.mp hA).2.2.1
  have hg : g • z=a • z := by
    change g.val • z=effectiveProjection a • z
    rw [hE]
  rw [hg,pairing,pairing]
  rw [TernaryThetaRamifiedOddFinite.normalized_invariant χ ⟨a,hga⟩,ha ⟨a,hga⟩]

lemma integral_domain_independent (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    TernaryThetaRamifiedOddDomainPairing.integral χ F τ=∫z in D,pairing χ F z τ :=
  (fundamental (q*q)).setIntegral_eq hD (pairing_invariant χ F ha τ)

lemma integrable_domain [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (hd : AllCuspDecay F)
    (τ : ℍ) {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z=>pairing χ F z τ) (volume.restrict D) := by
  exact (hD.integrableOn_iff (fundamental (q*q)) (pairing_invariant χ F ha τ)).mpr
    (integrable_pairing χ F hF hd τ)

end DirichletWeylBound.TernaryThetaRamifiedOddLift
