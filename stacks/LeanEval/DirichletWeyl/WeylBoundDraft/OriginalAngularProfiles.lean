module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEProfileSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayUniqueness
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalAngularProfiles
open Complex LegendreODEProfiles LegendreODEInitialUniqueness
open scoped ContDiff
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The literal original whole-ray period. -/
def ray (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) : ℝ→ℂ :=
  TernaryThetaRamifiedSplitPeriod.rayPeriod
    (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))

def evenCoefficient (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) : ℂ :=
  (OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1/2)*
    SelectedGammaUncompletion.gammaPair false (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*B.central k

def oddCoefficient (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) : ℂ :=
  Complex.I*(Real.pi:ℂ)*OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1*
    SelectedGammaUncompletion.gammaPair true (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*B.central k

omit [NeZero q] in
lemma deriv_zero_of_even (f : ℝ→ℂ) (he : ∀s,f (-s)=f s) : deriv f 0=0 := by
  have H := congrArg (fun f : ℝ→ℂ=>deriv f 0) (funext he)
  rw [deriv_comp_neg,neg_zero] at H
  linear_combination -H/2

/-- The actual even-character ray is the proved canonical even profile times the
literal original central period. Every positive eigenvalue, including exceptional ones, is retained. -/
lemma basis_even (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k=1)
    (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) (s : ℝ) :
    ray B k s=evenCoefficient B k*U (B.lam k) s := by
  have hs : ContDiff ℝ ∞ (ray B k) := ActualSplitRayMoments.basis_contDiff_rayPeriod B k hk
  have ho : Equation (B.lam k) (ray B k) := ActualSplitRayMomentODE.basis_rayPeriod_ode B k hk
  have h0 : ray B k 0=evenCoefficient B k :=
    (TernaryThetaRamifiedEvenSplitPeriod.actual_ray_zero χ (B.vector k) (B.lam k) (B.he k)).trans
      (OriginalEvenCentralPeriod.basis_period B k hk hχ hρ)
  have h1 : deriv (ray B k) 0=0 :=
    deriv_zero_of_even _ (TernaryThetaRamifiedEvenSplitPeriod.basis_ray_even χ B k hk hχ)
  have H := eq_of_initial hs (contDiff_const.mul (U_smooth (B.lam k))) ho
    (scale (U_smooth (B.lam k)) (U_ode (B.lam k)) (evenCoefficient B k))
    (by simpa only [(U_initial (B.lam k)).1,mul_one] using h0)
    (by simpa only [deriv_scale (U_smooth (B.lam k)),(U_initial (B.lam k)).2,mul_zero] using h1)
  exact congrFun H s

/-- The actual odd-character ray is the proved canonical odd profile times its
literal original central slope I*pi*rho1*GammaPair(true)*central. -/
lemma basis_odd (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k=1)
    (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) (s : ℝ) :
    ray B k s=oddCoefficient B k*V (B.lam k) s := by
  have hs : ContDiff ℝ ∞ (ray B k) := ActualSplitRayMoments.basis_contDiff_rayPeriod B k hk
  have ho : Equation (B.lam k) (ray B k) := ActualSplitRayMomentODE.basis_rayPeriod_ode B k hk
  have hR : OriginalReflection.operator χ (B.vector k).val=(B.vector k).val := by
    simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k
  have h0 : ray B k 0=0 := SplitRaySymmetry.actual_odd_rayPeriod_zero χ (B.vector k) (B.lam k)
    (B.he k) (B.e k).property hχ hR
  have h1 : deriv (ray B k) 0=oddCoefficient B k :=
    (ActualSplitRayCentralSlope.basis_hasDerivAt_zero B k hk hχ hρ).deriv
  have H := eq_of_initial hs (contDiff_const.mul (V_smooth (B.lam k))) ho
    (scale (V_smooth (B.lam k)) (V_ode (B.lam k)) (oddCoefficient B k))
    (by simpa only [(V_initial (B.lam k)).1,mul_zero] using h0)
    (by simpa only [deriv_scale (V_smooth (B.lam k)),(V_initial (B.lam k)).2,mul_one] using h1)
  exact congrFun H s

end DirichletWeylBound.OriginalAngularProfiles
