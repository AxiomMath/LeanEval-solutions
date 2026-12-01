module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalSignedTwistedCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualParityMellinSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistZero
open Complex MeasureTheory Set EffectiveNebentypus AutomorphicLaplacian
open OriginalGaussTwist
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
  (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
  (c : ℂ) (hR : OriginalReflection.operator χ u.val=c • u.val)

include hχ hc hT hR in
/-- Zero first original coefficient forces the TRUE finite Gauss twist to vanish everywhere. -/
theorem function_zero (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0) :
    function χ u lam he=0 := by
  exact ActualParityMellinSeries.eq_zero _ (smooth χ u lam he)
    (OriginalGaussTwistFourier.periodic χ u lam he hc)
    (Complex.sqrt (1/4-(lam:ℂ))) (OriginalSignedTwistedCoefficients.coefficient χ u lam he)
    (fun n y hy => OriginalGaussTwistFourier.coefficient χ u lam he hc hχ n hy)
    (OriginalSignedTwistedCoefficients.all_zero χ u lam he μ hT c hR h₁)

end DirichletWeylBound.OriginalGaussTwistZero
