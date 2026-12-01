module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaCutoffGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffGreenLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCoordinateGradient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaGreen
open UpperHalfPlane Complex MeasureTheory Filter
open CompactQuotientGreen TernaryThetaCosetKernel TernaryThetaDiscriminant
open TernaryThetaPrincipalDomain EffectiveNebentypus ModularHeightCutoff
open scoped ContDiff Topology ComplexConjugate

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
lemma integrable_laplacian (r : Residues (q*q)) (τ : ℍ) :
    Integrable (fun z => star (OriginalGaussTwist.function χ u lam he z)*
      Delta (fun w => normalized (q*q) r w τ) z) (volume.restrict (domain (q*q))) :=
  FiniteTileDecayPairing.integrable (q*q) _ _ (OriginalGaussTwist.continuous χ u lam he)
    (continuous_Delta ((ActualThetaCutoffGreen.kernel_smooth (q*q) r τ).of_le (by simp)))
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) 6
    (TernaryThetaCoordinateGradient.laplacian_growth (q*q) r τ)

include hc in
/-- Green exchange on the entire original principal domain, obtained from the actual
invariant compact exhaustion and every-cusp exponential decay of the original twist. -/
lemma green (r : Residues (q*q)) (τ : ℍ) :
    (∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z)*
      Delta (fun w => normalized (q*q) r w τ) z) =
    (lam : ℂ)*(∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z)*
      normalized (q*q) r z τ) := by
  let F : ℍ → ℂ := fun z => normalized (q*q) r z τ
  let G : ℍ → ℂ := OriginalGaussTwist.function χ u lam he
  have hs := ActualThetaCutoffGreen.kernel_smooth (q*q) r τ
  have hF : Continuous F := continuous_of_coord hs.continuousOn
  have hG : Continuous G := OriginalGaussTwist.continuous χ u lam he
  have hd := ActualClassicalThetaLift.all_cusp_decay χ u lam he hc
  have h0 := TernaryThetaDomainPairing.integrable_pairing (q*q) G hG r hd τ
  have hL := integrable_laplacian χ u lam he hc r τ
  have h1 := FiniteTileDecayPairing.integrable (q*q) G
    (TernaryThetaCoordinateGradient.scaledGradient (q*q) r τ 1) hG
    (TernaryThetaCoordinateGradient.continuous_scaledGradient (q*q) r τ 1) hd 6
    (TernaryThetaCoordinateGradient.gradient_growth (q*q) r τ).1
  have hI := FiniteTileDecayPairing.integrable (q*q) G
    (TernaryThetaCoordinateGradient.scaledGradient (q*q) r τ Complex.I) hG
    (TernaryThetaCoordinateGradient.continuous_scaledGradient (q*q) r τ Complex.I) hd 6
    (TernaryThetaCoordinateGradient.gradient_growth (q*q) r τ).2
  have ht := CutoffGreenLimit.integral_cutoff_tendsto F G (volume.restrict (domain (q*q))) hF hG h0
  have hLt := CutoffGreenLimit.integral_Delta_cutoff_tendsto F G
    (volume.restrict (domain (q*q))) hs hG h0 hL h1 hI
  apply tendsto_nhds_unique hLt
  apply (tendsto_const_nhds.mul ht).congr'
  filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
  simpa only [F,G,Complex.star_def,mul_comm] using
    (ActualThetaCutoffGreen.green χ u lam he hc hY r τ).symm

end DirichletWeylBound.ActualThetaGreen
