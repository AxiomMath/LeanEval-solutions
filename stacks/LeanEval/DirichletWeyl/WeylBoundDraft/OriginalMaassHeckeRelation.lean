module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeMultiplicativity
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeSquare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalMaassHeckeRelation
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual canonical normalized coefficient at zero is zero, including level one. -/
lemma coefficient_zero : OriginalHeckeNormalization.coefficient χ u lam he 0=0 := by
  rw [OriginalHeckeNormalization.coefficient_eq]
  simp only [Nat.cast_zero,OriginalHeckeCoefficients.coefficient_zero,mul_zero,zero_div]

/-- Genuine original normalized prime eigen-equations produce the complete algebraic AFE input. -/
theorem relation (μ : ℕ → ℝ)
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
    (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    HeckeSquare.HeckeRelation q (OriginalHeckeNormalization.coefficient χ u lam he) := by
  exact ⟨coefficient_zero χ u lam he,OriginalHeckeNormalization.divisor_product χ u lam he μ hT h₁⟩

end DirichletWeylBound.OriginalMaassHeckeRelation
