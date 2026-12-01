module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistCompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistLSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistZero

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalTwistIdentification
open Complex MeasureTheory Set EffectiveNebentypus AutomorphicLaplacian
open OriginalTwistCompletion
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
/-- Actual first-coefficient vanishing forces the geometric twist, whole completion and whole L-function to vanish. -/
theorem zero_branch (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0) :
    OriginalGaussTwist.function χ u lam he=0 ∧
    (∀ s : ℂ, completed χ u lam he c s=0) ∧
    (∀ s : ℂ, LFunction χ u lam he c s=0) := by
  have hG := OriginalGaussTwistZero.function_zero χ hχ u lam he hc μ hT c hR h₁
  exact ⟨hG,completed_of_zero χ u lam he hG c,LFunction_of_zero χ u lam he hG c⟩

include hχ hc hT hR in
/-- Genuine right-half-plane identification, with the geometric zero-first-coefficient branch included. -/
theorem LFunction_eq (hL : 0≤lam) (hcsq : c^2=1) {s : ℂ} (hs : 3<s.re) :
    LFunction χ u lam he c s=LSeries (OriginalHeckeNormalization.coefficient χ u lam he) s := by
  by_cases h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · rw [(zero_branch χ hχ u lam he hc μ hT c hR h₁).2.2 s]
    have hA : OriginalHeckeNormalization.coefficient χ u lam he=0 := by
      funext n
      simp only [OriginalHeckeNormalization.coefficient,h₁,div_zero,Pi.zero_apply]
    rw [hA]
    simp
  · exact OriginalTwistLSeries.LFunction_eq_LSeries χ hχ u lam he hc μ hT c hR hL hcsq h₁ hs

end DirichletWeylBound.OriginalTwistIdentification
