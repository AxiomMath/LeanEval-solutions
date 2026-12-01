module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIsotropicVanishing
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCuspMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaZeroPointPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaIsotropicPeriods
open UpperHalfPlane Complex Matrix MeasureTheory Set
open TernaryTraceZero TernaryThetaInvariant TernaryThetaDiscriminant TernaryThetaCosetKernel
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods
open TernaryThetaOrbitPeriods TernaryThetaKernelCoefficient EffectiveNebentypus CuspTailEnergy
open scoped MatrixGroups

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
lemma principal_cusp_mean (σ : SL(2,ℤ)) (y : ℝ) (hy : 0<y) :
    (∫x in Ico (0:ℝ) ((q*q:ℕ):ℝ), OriginalGaussTwist.function χ u lam he (σ • horizontal y hy x))=0 := by
  apply PrincipalCuspMean.integral_zero (q*q) σ _ (OriginalGaussTwist.continuous χ u lam he)
  · intro y hy
    have hp := OriginalAllCuspZeroMode.slice_periodic (1 : DirichletCharacter ℂ (q*q))
      (F:=OriginalGaussTwist.function χ u lam he)
      (by intro g z;rw [ClassicalTwistCuspMeans.trivial_nebentypus,one_mul];exact ClassicalTwistCuspidal.level χ u lam he hc g z)
      σ (ClassicalTwistCuspidal.singular σ) hy
    rw [PrincipalCuspMean.slice_eq (q*q) _ σ y hy] at hp
    exact hp
  · intro y hy
    have hz := ClassicalTwistCuspidal.all_cusp_mean χ u lam he hc σ hy
    rw [PrincipalCuspMean.slice_eq (q*q) _ σ y hy] at hz
    exact hz

include hc in
/-- Every genuinely nonzero isotropic orbit period of the literal original q²
input vanishes, by its actual cusp mean and full stabilizer-domain unfolding. -/
lemma nonzero_orbit_period (r : Residues (q*q)) (n : ℤ) (w : Fiber (q*q) r n)
    (hq : quadratic (point (q*q) r w)=0) (hne : point (q*q) r w≠0)
    (v : ℝ) (hv : 0<v) :
    orbitPeriod (q*q) r n (OriginalGaussTwist.function χ u lam he) v w=0 := by
  obtain ⟨σ,t,ht,hw⟩ := TernaryThetaNilpotentCusp.point_nonzero_normal_form (q*q) r w hq hne
  exact TernaryThetaIsotropicVanishing.orbitPeriod_zero (q*q) r n w σ (t:ℝ)
    (by exact_mod_cast ht) hw _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaCutoffGreen.input_invariant χ u lam he hc)
    (principal_cusp_mean χ u lam he hc σ) v hv

include hc in
lemma orbit_period_zero (hlam : lam≠0) (r : Residues (q*q)) (n : ℤ) (w : Fiber (q*q) r n)
    (hq : quadratic (point (q*q) r w)=0) (v : ℝ) (hv : 0<v) :
    orbitPeriod (q*q) r n (OriginalGaussTwist.function χ u lam he) v w=0 := by
  by_cases hw : point (q*q) r w=0
  · rw [TernaryThetaZeroPointPeriod.orbit_period (q*q) r n w hw _
      (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
      (ActualThetaCutoffGreen.input_invariant χ u lam he hc) v hv,
      ActualThetaZeroMean.mean_zero χ u lam he hc hlam]
  · exact nonzero_orbit_period χ u lam he hc r n w hq hw v hv

include hc in
/-- Every actual shifted Fourier coefficient of frequency zero vanishes, including
all shifted cosets, the zero vector and every nonzero isotropic orbit. -/
lemma zero_frequency_coefficient (hlam : lam≠0) (r : Residues (q*q)) (n : ℤ)
    (hn : TernaryThetaFrequency.frequency (q*q) r n=0) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) r n (ActualClassicalThetaLift.lift χ u lam he r) v hv=0 := by
  change coefficient (q*q) r n (TernaryThetaLift.lift (q*q) (OriginalGaussTwist.function χ u lam he) r) v hv=0
  rw [coefficient_orbits (q*q) r n _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaCutoffGreen.input_invariant χ u lam he hc) v hv]
  have hz (o : Orbits (q*q) r n) :
      orbitPeriod (q*q) r n (OriginalGaussTwist.function χ u lam he) v o.out=0 := by
    apply orbit_period_zero χ u lam he hc hlam r n o.out _ v hv
    rw [TernaryThetaFrequency.quadratic_point,o.out.property,hn]
  simp only [hz,tsum_zero,mul_zero]

end DirichletWeylBound.ActualThetaIsotropicPeriods
