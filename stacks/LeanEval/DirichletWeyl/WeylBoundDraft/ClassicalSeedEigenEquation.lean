module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEigenDistribution
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactHyperbolicGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspidal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalSeedEigenEquation
open Complex UpperHalfPlane MeasureTheory WeightedGradientL2 CompactQuotientL2
open CuspidalZeroMode EffectiveNebentypus CompactEuclideanGreen CuspScaling TransportedSmoothSeed
open CompactQuotientGreen
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- The actual distributional eigen-equation, tested against genuine compact smooth seeds. -/
def Equation (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ) : Prop :=
  ∀φ : SmoothSeed,
    (∫z : ℍ,hypLap φ.val z*conj (representative χ f z))=
      (lam:ℂ)*∫z : ℍ,φ.val z*conj (representative χ f z)

lemma of_smooth (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ) (F : ℍ→ℂ)
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hrep : representative χ f=ᵐ[volume] F) (he : ∀z,Delta F z=(lam:ℂ)*F z) :
    Equation χ f lam := by
  intro φ
  have h := (CompactHyperbolicGreen.green φ.property.1 φ.property.2
    (hF.of_le (by simp))).2.2
  change (∫z : ℍ,hypLap φ.val z*conj (coord F z))=
    ∫z : ℍ,φ.val z*conj (Delta F z) at h
  simp_rw [coord_coe,he,map_mul,conj_ofReal] at h
  have hh : (∫z : ℍ,φ.val z*((lam:ℂ)*conj (F z)))=
      (lam:ℂ)*∫z : ℍ,φ.val z*conj (F z) := by
    rw [←integral_const_mul]
    congr 1
    funext z
    ring
  rw [hh] at h
  calc
    _ = ∫z : ℍ,hypLap φ.val z*conj (F z) :=
      integral_congr_ae (hrep.mono (fun z hz => by rw [hz]))
    _ = _ := h
    _ = _ := congrArg ((lam:ℂ)*·) (integral_congr_ae
      (hrep.symm.mono (fun z hz => by dsimp only; rw [hz])))

lemma cusp (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
    (hw : Equation χ f lam) (σ : KloostermanCosets.SL2) (φ : SmoothSeed) :
    (∫z : ℍ,hypLap φ.val z*conj (representative χ f (scaling q σ•z)))=
      (lam:ℂ)*∫z : ℍ,φ.val z*conj (representative χ f (scaling q σ•z)) := by
  have h := hw (seed (scaling q σ)⁻¹ (OriginalResolventCuspDistribution.scaling_inv_pos σ) φ)
  simpa only [starRingEnd_apply,pair_integral,lap_pair_integral,inv_inv] using h

lemma actual_twist (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    Equation (1 : DirichletCharacter ℂ (q*q))
      ((ClassicalTwistL2.actual χ u lam he hc).toLp (OriginalGaussTwist.function χ u lam he)) lam := by
  apply of_smooth _ _ _ _ (OriginalGaussTwist.smooth χ u lam he) _
    (OriginalClassicalGaussTwist.eigen χ u lam he)
  apply (EquivariantDomainL2.ae_domain_iff _ (representative_automorphic _ _)
    (ClassicalTwistCuspidal.automorphic χ u lam he hc)).mp
  exact (representative_ae_domain _ _).trans (MemLp.coeFn_toLp _)

end DirichletWeylBound.ClassicalSeedEigenEquation
