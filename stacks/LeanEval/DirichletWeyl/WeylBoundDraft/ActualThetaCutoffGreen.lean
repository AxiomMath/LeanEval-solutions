module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCutoffGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaCutoffGreen
open UpperHalfPlane Complex MeasureTheory Set
open CompactQuotientGreen CompactPoincareSeries TernaryThetaCosetKernel
open TernaryThetaDiscriminant TernaryThetaPrincipalDomain HyperbolicQuotient
open ModularHeightCutoff EffectiveNebentypus
open scoped ContDiff ComplexConjugate

lemma kernel_smooth (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    ContDiffOn ℝ ∞ (coord (fun z => normalized N r z τ)) upper := by
  rw [←TernaryThetaCosetZDifferential.ordinary_onH]
  have h : ContDiffOn ℝ ∞
      (ComplexPlaneLaplacian.planeCoord (TernaryThetaCosetZDifferential.ordinary N r τ)) upper :=
    (TernaryThetaCosetZDifferential.contDiffOn_ordinary N r τ).comp
      Complex.equivRealProdCLM.contDiff.contDiffOn (fun _ hz => hz)
  exact h.congr (fun _ hz => ComplexPlaneLaplacian.coord_onH_eq hz)

lemma kernel_invariant (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ)
    (g : group N) (z : ℍ) : normalized N r (g • z) τ = normalized N r z τ := by
  obtain ⟨a,ha,he⟩ := g.property
  have hg : g • z = a • z := by
    change g.val • z = effectiveProjection a • z
    rw [he]
  rw [hg]
  exact TernaryThetaPrincipalInvariant.normalized_invariant ⟨a,ha⟩ r z τ

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
lemma input_invariant (g : group (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ u lam he (g • z) = OriginalGaussTwist.function χ u lam he z := by
  obtain ⟨a,ha,hg⟩ := g.property
  have hz : g • z = a • z := by
    change g.val • z = effectiveProjection a • z
    rw [hg]
  rw [hz]
  exact ClassicalTwistCuspidal.level χ u lam he hc
    (TernaryThetaDualAction.principal ⟨a,ha⟩) z

include hc in
/-- True Green identity on the original q² principal domain for the actual truncated theta
kernel and original twisted Maass vector. No untruncated boundary limit is asserted here. -/
lemma green {Y : ℝ} (hY : 3 ≤ Y) (r : Residues (q*q)) (τ : ℍ) :
    (∫ z in domain (q*q),
      Delta (fun w => cutoff Y w * normalized (q*q) r w τ) z *
        conj (OriginalGaussTwist.function χ u lam he z)) =
      (lam : ℂ) * ∫ z in domain (q*q), cutoff Y z * normalized (q*q) r z τ *
        conj (OriginalGaussTwist.function χ u lam he z) := by
  have h := SubgroupCutoffGreen.green (group (q*q)) hY
    (fun z => normalized (q*q) r z τ) (OriginalGaussTwist.function χ u lam he)
    (kernel_smooth (q*q) r τ) ((OriginalGaussTwist.smooth χ u lam he).of_le (by simp))
    (kernel_invariant (q*q) r τ) (input_invariant χ u lam he hc)
  calc
    _ = ∫ z in domain (q*q), cutoff Y z * normalized (q*q) r z τ *
        conj (Delta (OriginalGaussTwist.function χ u lam he) z) := h.2.2
    _ = ∫ z in domain (q*q), (lam : ℂ) * (cutoff Y z * normalized (q*q) r z τ *
        conj (OriginalGaussTwist.function χ u lam he z)) := by
      apply setIntegral_congr_fun (measurableSet_domain _)
      intro z _
      dsimp only
      rw [OriginalClassicalGaussTwist.eigen,map_mul,Complex.conj_ofReal]
      ring
    _ = _ := integral_const_mul _ _

end DirichletWeylBound.ActualThetaCutoffGreen
