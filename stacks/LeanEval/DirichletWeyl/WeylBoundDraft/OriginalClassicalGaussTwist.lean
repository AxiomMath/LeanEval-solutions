module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTranslationLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalEigenvector
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeBesselProfiles

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalClassicalGaussTwist
open Complex UpperHalfPlane MeasureTheory Set CompactQuotientGreen
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual normalized finite rational-translation twist has the same classical eigenvalue. -/
lemma eigen (z : ℍ) : Delta (OriginalGaussTwist.function χ u lam he) z=
    (lam:ℂ)*OriginalGaussTwist.function χ u lam he z := by
  rw [OriginalGaussTwist.eq_value]
  exact FiniteTranslationLaplacian.eigen _ _ (FrickeSmoothRepresentative.smooth χ u lam he)
    (lam:ℂ) (OriginalClassicalEigenvector.Delta_function χ u lam he
      (FrickeSmoothRepresentative.index q) (FrickeSmoothRepresentative.singular χ)) z

/-- The first original coefficient forces the literal geometric twist to be nonzero. -/
lemma nonzero (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hχ : χ.IsPrimitive)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    OriginalGaussTwist.function χ u lam he≠0 := by
  intro hz
  apply hρ
  apply HeckeBesselProfiles.cancel_profile (Complex.sqrt (1/4-(lam:ℂ))) (n:=1) (by norm_num)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro y hy
  have h := OriginalGaussTwistFourier.coefficient χ u lam he hc hχ 1 hy
  rw [hz] at h
  simpa [SmoothInfinityCoefficient.coefficient,UnitIntervalFourier.coeff,
    OriginalSignedTwistedCoefficients.coefficient] using h.symm

/-- All signed coefficients are those of the actual geometric twist, not a new formal L-series. -/
lemma fourier (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hχ : χ.IsPrimitive)
    (n : ℤ) {y : ℝ} (hy : 0<y) :
    SmoothInfinityCoefficient.coefficient (OriginalGaussTwist.function χ u lam he) n y=
      χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he n*
        OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y :=
  OriginalGaussTwistFourier.coefficient χ u lam he hc hχ n hy

end DirichletWeylBound.OriginalClassicalGaussTwist
