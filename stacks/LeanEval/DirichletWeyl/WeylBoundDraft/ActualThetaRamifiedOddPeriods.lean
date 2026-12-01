module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddOrbitPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedOddLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaRamifiedOddPeriods
open UpperHalfPlane Complex MeasureTheory EffectiveNebentypus HyperbolicQuotient CongruenceSubgroup
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddOrbitPeriods
open TernaryThetaKernelCoefficient (coefficient)
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma input_invariant (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (g : group (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ u lam he (g • z)=OriginalGaussTwist.function χ u lam he z := by
  obtain ⟨a,ha,hg⟩ := g.property
  have hz : g • z=a • z := by
    change g.val • z=effectiveProjection a • z
    rw [hg]
  rw [hz]
  exact ClassicalTwistCuspidal.level χ u lam he hc ⟨a,(Gamma_mem.mp ha).2.2.1⟩ z

/-- Exact Fourier coefficient of the ORIGINAL ramified lift, unfolded over true effective stabilizers. -/
lemma coefficient_orbits (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (n : ℤ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 n (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∑'o : Orbits (q*q) 0 n,orbitPeriod χ n (OriginalGaussTwist.function χ u lam he) v o.out :=
  TernaryThetaRamifiedOddOrbitPeriods.coefficient_orbits χ n _
    (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (input_invariant χ u lam he hc) v hv

lemma orbit_integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (n : ℤ) (w : Fiber (q*q) 0 n) (v : ℝ) (hv : 0<v) :
    IntegrableOn (fun z=>star (OriginalGaussTwist.function χ u lam he z)*gaussian χ v w z)
      (RelativePrincipalDomain.domain (group (q*q)) (MulAction.stabilizer (group (q*q)) w)) :=
  (TernaryThetaRamifiedOddOrbitPeriods.orbit_period χ n _
    (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (input_invariant χ u lam he hc) w v hv).1

/-- The split norm-one coefficient, with the original character, source and degree unchanged. -/
lemma coefficient_one (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 1 (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∑'o : Orbits (q*q) 0 1,orbitPeriod χ 1 (OriginalGaussTwist.function χ u lam he) v o.out :=
  coefficient_orbits χ u lam he hc 1 v hv

/-- The actual odd-character zero mode vanishes because every original isotropic summand is zero. -/
lemma coefficient_zero (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hχ : χ (-1)= -1)
    (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 0 (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=0 :=
  TernaryThetaRamifiedOddSupport.lift_coefficient_zero χ hχ _
    (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) v hv

end DirichletWeylBound.ActualThetaRamifiedOddPeriods
