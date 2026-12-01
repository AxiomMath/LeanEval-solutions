module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCanonicalFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignedTwistedCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistFourier
open EffectiveNebentypus AutomorphicLaplacian OriginalGaussTwist
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
/-- Actual original finite Gauss twists have literal period-one horizontal slices. -/
theorem periodic (y : ℝ) (hy : 0<y) :
    Function.Periodic (fun x : ℝ => function χ u lam he (UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ))) 1 :=
  GaussTwistFourier.periodic χ _ hy (OriginalCanonicalFourier.periodic χ u lam he hc y hy)

include hc in
/-- Every signed Fourier coefficient of the actual original primitive twist has the true K profile,
including the literal zero coefficient and every positive height. -/
theorem coefficient (hχ : χ.IsPrimitive) (n : ℤ) {y : ℝ} (hy : 0<y) :
    SmoothInfinityCoefficient.coefficient (function χ u lam he) n y=
      OriginalSignedTwistedCoefficients.coefficient χ u lam he n *
        OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y := by
  change SmoothInfinityCoefficient.coefficient (GaussTwist.apply χ (FrickeSmoothRepresentative.function χ u lam he)) n y=_
  rw [GaussTwistFourier.coefficient χ hχ _ (FrickeSmoothRepresentative.smooth χ u lam he) hy
    (OriginalCanonicalFourier.periodic χ u lam he hc y hy) n,
    OriginalCanonicalFourier.coefficient χ u lam he hc n hy]
  simp only [OriginalSignedTwistedCoefficients.coefficient,mul_assoc]

end DirichletWeylBound.OriginalGaussTwistFourier
