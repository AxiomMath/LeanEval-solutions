module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAllSplitPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedOddPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaFiniteSplitPeriods
open UpperHalfPlane Complex MeasureTheory EffectiveNebentypus HyperbolicQuotient CongruenceSubgroup
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddOrbitPeriods
open TernaryThetaFiniteSplitOrbits TernaryThetaKernelCoefficient
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- All original effective split orbits, with literal source and original covering normalization. -/
lemma coefficient_one (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 1 (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∑o : Orbits (q*q) 0 1,orbitPeriod χ 1 (OriginalGaussTwist.function χ u lam he) v o.out :=
  coefficient_finite_orbits χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaRamifiedOddPeriods.input_invariant χ u lam he hc) v hv

/-- Full finite orbit kernel formula for the literal original theta lift. -/
lemma coefficient_integral (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 1 (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∫z : ℍ,star (OriginalGaussTwist.function χ u lam he z)*
          ∑o : Orbits (q*q) 0 1,gaussian χ v o.out z :=
  TernaryThetaAllSplitPeriods.coefficient_finite_integral χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaRamifiedOddPeriods.input_invariant χ u lam he hc) v hv

end DirichletWeylBound.ActualThetaFiniteSplitPeriods
