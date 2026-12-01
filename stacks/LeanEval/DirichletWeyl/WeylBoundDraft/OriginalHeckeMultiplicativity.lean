module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeDivisorProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeNormalization
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (μ : ℕ → ℝ)

/-- The literal coefficients obey the full good-divisor Hecke product. -/
theorem divisor_product
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
    (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    coefficient χ u lam he m*coefficient χ u lam he n=
      ∑ d ∈ (Nat.gcd m n).divisors.filter (fun d => d.Coprime q), coefficient χ u lam he (m*n/d^2) := by
  exact HeckePrimeRecursion.divisor_product q
    (fun p hp hpq k hk _ => recurrence χ u lam he μ hT p hp hpq k hk)
    (coefficient_one χ u lam he h₁) (fun n hnq => coefficient_bad χ u lam he hnq) m n hm hn

/-- The complete alternative for actual original infinity coefficients retains the vanishing branch. -/
def Laws : Prop :=
  (OriginalHeckeCoefficients.coefficient χ u lam he 1=0 ∧
    (∀ n : ℕ, 0<n → n.Coprime q → OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=0) ∧
    (∀ n : ℕ, 0<n → OriginalTwistedHeckeRecurrence.coefficient χ u lam he n=0) ∧
    ∀ weight : ℕ → ℂ, (∑' n : ℕ, OriginalTwistedHeckeRecurrence.coefficient χ u lam he (n+1)*weight n)=0) ∨
  (OriginalHeckeCoefficients.coefficient χ u lam he 1≠0 ∧ coefficient χ u lam he 1=1 ∧
    (∀ n : ℕ, ¬ n.Coprime q → coefficient χ u lam he n=0) ∧
    (∀ p : ℕ, p.Prime → p.Coprime q → coefficient χ u lam he p=(μ p:ℂ)) ∧
    (∀ n : ℕ, 0<n → ((coefficient χ u lam he n).re:ℂ)=coefficient χ u lam he n) ∧
    (∀ m n : ℕ, 0<m → 0<n → m.Coprime n →
      coefficient χ u lam he (m*n)=coefficient χ u lam he m*coefficient χ u lam he n) ∧
    ∀ m n : ℕ, 0<m → 0<n → coefficient χ u lam he m*coefficient χ u lam he n=
      ∑ d ∈ (Nat.gcd m n).divisors.filter (fun d => d.Coprime q), coefficient χ u lam he (m*n/d^2))

/-- Actual original eigen-equations imply the complete coefficient alternative. -/
theorem laws
    (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
      let : Fact p.Prime := ⟨hp⟩
      χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val) : Laws χ u lam he μ := by
  by_cases h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0
  · exact Or.inl ⟨h₁,original_zero χ u lam he μ hT h₁,twisted_zero χ u lam he μ hT h₁,
      twisted_series_zero χ u lam he μ hT h₁⟩
  · exact Or.inr ⟨h₁,coefficient_one χ u lam he h₁,fun _ hn => coefficient_bad χ u lam he hn,
      coefficient_prime χ u lam he μ hT h₁,coefficient_real χ u lam he μ hT h₁,
      multiplicative χ u lam he μ hT h₁,divisor_product χ u lam he μ hT h₁⟩

end DirichletWeylBound.OriginalHeckeNormalization
