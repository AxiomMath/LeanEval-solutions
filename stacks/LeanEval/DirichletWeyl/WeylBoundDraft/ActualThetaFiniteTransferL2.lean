module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteTransferCover
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileDecayPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaFiniteTransferL2
open UpperHalfPlane MeasureTheory HyperbolicQuotient TernaryThetaPrincipalDomain
open TernaryThetaDomainPairing TernaryThetaFiniteRationalTransfer
open TernaryThetaRationalSplitConjugacy TernaryThetaEffectiveOrbits
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- All-cusp decay and actual automorphy give a global almost-everywhere bound. -/
lemma global_ae_bound (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) :
    ∃B : ℝ,0≤B ∧ ∀ᵐ z : ℍ,‖F z‖≤B := by
  have hp : FiniteTileDecayPairing.PolynomialGrowth (fun _ : ℍ=>(1:ℂ)) 0 := by
    intro σ
    refine ⟨1,by norm_num,?_⟩
    intro z _ _
    simp
  obtain ⟨B,hB,h⟩ := FiniteTileDecayPairing.domain_bound (q*q) F (fun _=>1)
    hF continuous_const hd 0 hp
  refine ⟨B,hB,?_⟩
  filter_upwards [ae_covers_subgroupDomain (group (q*q))] with z hz
  obtain ⟨g,hg⟩ := hz
  have hh := h (g • z) hg
  simpa only [hI,norm_mul,norm_star,norm_one,mul_one] using hh

/-- Finite actual rational translates retain the original genuine global mass bound. -/
lemma transfer_ae_bound (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) {B : ℝ}
    (hB : 0≤B) (hb : ∀ᵐ z : ℍ,‖F z‖≤B) :
    ∃A : ℝ,0≤A ∧ ∀ᵐ z : ℍ,‖transfer χ F z‖≤A := by
  let A := (∑o : Orbits (q*q) 0 1,‖χ (o.out.val 0:ZMod q)‖)*B
  refine ⟨A,mul_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) hB,?_⟩
  have ht : ∀ᵐ z : ℍ,∀o : Orbits (q*q) 0 1,‖F (real o.out • z)‖≤B := by
    apply Filter.eventually_all.mpr
    intro o
    have ho := (TernaryThetaRationalSplitGaussian.measure_preserving o.out).quasiMeasurePreserving.ae hb
    exact ho
  filter_upwards [ht] with z hz
  calc
    ‖transfer χ F z‖≤∑o : Orbits (q*q) 0 1,
        ‖star (χ (o.out.val 0:ZMod q))*F (real o.out • z)‖ := norm_sum_le _ _
    _≤∑o : Orbits (q*q) 0 1,‖χ (o.out.val 0:ZMod q)‖*B := by
      apply Finset.sum_le_sum
      intro o ho
      rw [norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_left (hz o) (norm_nonneg _)
    _=A := (Finset.sum_mul _ _ _).symm

variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (EffectiveNebentypus.character χ) (EffectiveNebentypus.norm_character χ))
  (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (EffectiveNebentypus.character χ)
    (EffectiveNebentypus.norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_ae_bound (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃A : ℝ,0≤A ∧ ∀ᵐ z : ℍ,‖ActualThetaFiniteRationalTransfer.source χ u lam he z‖≤A := by
  obtain ⟨B,hB,hb⟩ := global_ae_bound (q:=q) _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaRamifiedOddPeriods.input_invariant χ u lam he hc)
  exact transfer_ae_bound χ _ hB hb

/-- Actual square integrability on any finite principal cover, in particular level 4q². -/
lemma memLp (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (N : ℕ) [NeZero N] :
    MemLp (ActualThetaFiniteRationalTransfer.source χ u lam he) 2 (volume.restrict (domain N)) := by
  let : IsFiniteMeasure (volume.restrict (domain N)) := ⟨by simpa using volume_lt_top N⟩
  obtain ⟨A,hA,h⟩ := actual_ae_bound χ u lam he hc
  exact MemLp.of_bound (ActualThetaFiniteRationalTransfer.continuous χ u lam he).aestronglyMeasurable A
    (ae_restrict_of_ae h)

/-- The genuine quotient-L² class on the explicit common principal cover. -/
def vector (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    Lp ℂ 2 (volume.restrict (domain (4*(q*q)))) :=
  (memLp χ u lam he hc (4*(q*q))).toLp (ActualThetaFiniteRationalTransfer.source χ u lam he)

lemma vector_ae (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    (vector χ u lam he hc:ℍ→ℂ)=ᵐ[volume.restrict (domain (4*(q*q)))]
      ActualThetaFiniteRationalTransfer.source χ u lam he :=
  MemLp.coeFn_toLp _

end DirichletWeylBound.ActualThetaFiniteTransferL2
