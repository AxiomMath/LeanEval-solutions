module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayCentralSlope
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayMomentODE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayUniqueness
open Complex UpperHalfPlane
open ActualSplitRayMoments ActualSplitRayCentralSlope ActualSplitRayMomentODE
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- The actual original whole-ray period and its derivative have a genuine global exponential envelope. -/
lemma basis_growth {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (s : ℝ) :
    let A := TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
    ‖(A s,deriv A s)‖≤‖(A 0,deriv A 0)‖*Real.exp ((2+|B.lam k|)*|s|) := by
  exact LegendreODEGrowth.bound (basis_contDiff_rayPeriod B k hk) (B.lam k)
    (basis_rayPeriod_ode B k hk) s

/-- For original odd χ and even source, the entire genuine ray period vanishes exactly when the
literal original central L-value vanishes. This uses the actual ODE and both initial data. -/
lemma basis_zero_iff {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))=0 ↔
      B.central k=0 := by
  let A := TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
  have hd : deriv A 0=0 ↔ B.central k=0 := basis_deriv_zero_iff B k hk hχ hρ
  constructor
  · intro hA
    apply hd.mp
    change A=0 at hA
    rw [hA]
    exact deriv_const _ _
  · intro hL
    have hR : OriginalReflection.operator χ (B.vector k).val=(B.vector k).val := by
      simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k
    have hA0 : A 0=0 := SplitRaySymmetry.actual_odd_rayPeriod_zero χ (B.vector k) (B.lam k)
      (B.he k) (B.e k).property hχ hR
    exact LegendreODEGrowth.eq_zero_of_initial_zero (basis_contDiff_rayPeriod B k hk) (B.lam k)
      (basis_rayPeriod_ode B k hk) hA0 (hd.mpr hL)

lemma basis_exists_nonzero_iff {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    (∃s : ℝ,TernaryThetaRamifiedSplitPeriod.rayPeriod
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) s≠0) ↔ B.central k≠0 := by
  classical
  rw [←not_iff_not,not_exists]
  simp only [not_not]
  rw [←basis_zero_iff B k hk hχ hρ]
  exact ⟨fun h=>funext h,fun h s=>congrFun h s⟩

end DirichletWeylBound.ActualSplitRayUniqueness
