module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOddCentralPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedOddPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaRamifiedSplitPeriod
open UpperHalfPlane Complex MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian OriginalCubicSpectralBasis
open TernaryThetaRamifiedSplitPeriod TernaryThetaRamifiedSplitGeometry
open TernaryThetaRamifiedOddOrbitPeriods
variable {q : ℕ} [NeZero q]
variable {χ : DirichletCharacter ℂ q} (B : Basis χ) (k : B.ι)

/-- The literal basis-vector diagonal orbit period is an absolutely integrable Gaussian transform
of its actual slanted source periods. -/
lemma diagonal_orbit (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(weight v s:ℂ)*star
      (rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) s)) ∧
    orbitPeriod χ 1 (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) v
      (diagonal (q:=q))=
      ∫ s : ℝ,(weight v s:ℂ)*star
        (rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) s) :=
  orbit_eq χ _ (OriginalGaussTwist.continuous χ (B.vector k) (B.lam k) (B.he k))
    (ActualClassicalThetaLift.all_cusp_decay χ (B.vector k) (B.lam k) (B.he k) (B.e k).property)
    (ActualThetaRamifiedOddPeriods.input_invariant χ (B.vector k) (B.lam k) (B.he k) (B.e k).property) v hv

lemma derivative_period_integrable :
    IntegrableOn (SelfFrickeProfiles.horizontal
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))) (Ioi 0) :=
  OriginalOddCentralPeriod.integrable χ (B.vector k) (B.lam k) (B.he k) (B.e k).property

/-- The exact ORIGINAL central value supplies the oriented split derivative period.
The radial Gaussian transform still requires its own archimedean evaluation. -/
lemma central_period (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    OriginalOddCentralPeriod.period χ (B.vector k) (B.lam k) (B.he k)=
      Complex.I*(Real.pi:ℂ)*OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1*
        SelectedGammaUncompletion.gammaPair true (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*B.central k :=
  OriginalOddCentralPeriod.basis_period B k hk hχ hρ

lemma central_zero_iff (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    B.central k=0 ↔ OriginalOddCentralPeriod.period χ (B.vector k) (B.lam k) (B.he k)=0 := by
  have h := OriginalOddCentralPeriod.period_zero_iff χ (B.vector k) (B.lam k) (B.he k) hχ (B.positive k) hρ
  simpa only [Basis.central,hk,Complex.ofReal_one] using h.symm

end DirichletWeylBound.ActualThetaRamifiedSplitPeriod
