module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianWeights
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAngularProfiles
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaRamifiedSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalAngularGaussianOrbits
open Complex MeasureTheory AngularGaussianWeights OriginalAngularProfiles LegendreODEProfileSymmetry
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Exact separation of the actual even original diagonal orbit into the conjugate
original central period and a universal real angular factor. -/
lemma basis_even (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k=1)
    (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) :
    TernaryThetaRamifiedEvenOrbitPeriods.orbitPeriod χ 1
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) v
      (TernaryThetaRamifiedSplitGeometry.diagonal (q:=q))=
      star (evenCoefficient B k)*(evenWeight (B.lam k) v:ℂ) := by
  rw [(TernaryThetaRamifiedEvenSplitPeriod.actual_orbit_eq χ (B.vector k) (B.lam k)
    (B.he k) (B.e k).property v hv).2,evenWeight_coe,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  change (gaussian v s:ℂ)*star (ray B k s)=
    star (evenCoefficient B k)*((gaussian v s:ℂ)*LegendreODEProfiles.U (B.lam k) s)
  rw [OriginalAngularProfiles.basis_even B k hk hχ hρ,star_mul,U_star]
  ring

/-- Exact separation of the actual odd original diagonal orbit into the conjugate
original central slope and a universal real angular factor. -/
lemma basis_odd (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k=1)
    (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0)
    (v : ℝ) (hv : 0<v) :
    TernaryThetaRamifiedOddOrbitPeriods.orbitPeriod χ 1
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) v
      (TernaryThetaRamifiedSplitGeometry.diagonal (q:=q))=
      star (oddCoefficient B k)*(oddWeight (B.lam k) v:ℂ) := by
  rw [(ActualThetaRamifiedSplitPeriod.diagonal_orbit B k v hv).2,oddWeight_coe,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  change ((2*s*gaussian v s:ℝ):ℂ)*star (ray B k s)=
    star (oddCoefficient B k)*(((2*s*gaussian v s:ℝ):ℂ)*LegendreODEProfiles.V (B.lam k) s)
  rw [OriginalAngularProfiles.basis_odd B k hk hχ hρ,star_mul,V_star]
  ring

end DirichletWeylBound.OriginalAngularGaussianOrbits
