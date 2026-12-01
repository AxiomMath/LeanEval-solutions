module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaCuspidalMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaIsotropicPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaIsotropicPeriods

set_option maxSynthPendingDepth 3

/-!
# POS-PSD auxiliary: regular representatives

`mop_psd` is proved for cusp vectors `f` having a *regular* representative `F` (continuous, `AllCuspDecay`,
mean zero over the principal domain, so that the vector Shintani lift is smooth and rapidly decaying).
The assembly applies it to `twistVec B k`, which is the (smooth, cuspidal) Gauss twist.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup
open TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2
variable {q : ℕ} [NeZero q]

/-- The Gauss twist of a cuspidal eigenvector is a regular representative: continuity
(`OriginalGaussTwist.continuous`), `AllCuspDecay` (`ActualClassicalThetaLift.all_cusp_decay`) are ported;
the new content is `∫_{domain} conj F = 0` (cuspidal zero mode of the twist at the cusp `∞`/all cusps) and the
(then automatic from decay) integrability. -/
theorem gaussTwist_regular (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    RegularRep q (OriginalGaussTwist.function χ u lam he) where
  continuous := OriginalGaussTwist.continuous χ u lam he
  decay := ActualClassicalThetaLift.all_cusp_decay χ u lam he hc
  integrable := ActualThetaZeroMean.integrable_conjugate χ u lam he hc
  mean := ActualThetaCuspidalMean.mean_zero χ u lam he hc

/-- The Gauss twist of a cuspidal eigenvector is a cuspidal regular representative: `Γ₀(q²)`-invariance
and vanishing horocycle means at all cusps (`ActualThetaIsotropicPeriods.principal_cusp_mean`). -/
theorem gaussTwist_cuspRegular (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    CuspRegularRep q (OriginalGaussTwist.function χ u lam he) where
  toRegularRep := gaussTwist_regular χ u lam he hc
  gamma0_inv γ hγ z := ClassicalTwistCuspidal.level χ u lam he hc ⟨γ, hγ⟩ z
  cusp_mean σ y hy := ActualThetaIsotropicPeriods.principal_cusp_mean χ u lam he hc σ y hy

/-- The Gauss twist function is a regular test function representing `twistVec` (the witness of
`twistVec_regular`). -/
theorem twistVec_regular' {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    IsRegTest q (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) ∧
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (twistVec B k)
        =ᵐ[volume.restrict (domain (q*q))]
        OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k) := by
  have hc : (B.vector k).val ∈ CuspidalZeroModeClosed.closedSubmodule χ := (B.e k).property
  set u := B.vector k
  set lam := B.lam k
  have he := B.he k
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    gaussTwist_cuspRegular χ u lam he hc⟩, ?_⟩
  · exact OriginalGaussTwist.smooth χ u lam he
  · intro γ z
    obtain ⟨γ', rfl⟩ := HyperbolicQuotient.gamma0Projection_surjective (q*q) γ
    rw [HyperbolicQuotient.gamma0Projection_smul]
    exact ClassicalTwistCuspidal.level χ u lam he hc γ' z
  · exact ActualClassicalThetaLift.all_cusp_decay χ u lam he hc
  · have hD : CompactQuotientGreen.Delta (OriginalGaussTwist.function χ u lam he) =
        fun z => (lam:ℂ) * OriginalGaussTwist.function χ u lam he z :=
      funext fun z => OriginalClassicalGaussTwist.eigen χ u lam he z
    rw [hD]
    intro σ
    obtain ⟨A, hA, b, hb, Y, h⟩ := ActualClassicalThetaLift.all_cusp_decay χ u lam he hc σ
    refine ⟨‖(lam:ℂ)‖ * A, by positivity, b, hb, Y, fun z hz => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
  · exact twist_hypGradNorm_decay χ u lam he hc
  · exact ae_restrict_of_ae (twistL2_represents_volume χ u lam he hc)

/-- The twist `twistVec` has a regular representative. -/
theorem twistVec_regular {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    ∃ F : ℍ → ℂ, IsRegTest q F ∧
      CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q)) (twistVec B k)
        =ᵐ[volume.restrict (domain (q*q))] F :=
  ⟨_, twistVec_regular' B k⟩

end DirichletWeylBound.POS
