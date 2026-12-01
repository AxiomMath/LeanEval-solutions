module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistedHeckeRecurrence
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeRecursionMultiplicative
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeRecursionReal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeNormalization
open EffectiveNebentypus AutomorphicLaplacian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Actual normalized twisted infinity coefficients; bad indices vanish by the character factor. -/
def coefficient (n : ℕ) : ℂ := OriginalTwistedHeckeRecurrence.coefficient χ u lam he n /
  OriginalHeckeCoefficients.coefficient χ u lam he 1

lemma coefficient_eq (n : ℕ) : coefficient χ u lam he n=
    χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)/
      OriginalHeckeCoefficients.coefficient χ u lam he 1 := rfl

lemma coefficient_bad {n : ℕ} (hn : ¬ n.Coprime q) : coefficient χ u lam he n=0 := by
  rw [coefficient,OriginalTwistedHeckeRecurrence.coefficient_bad χ u lam he hn,zero_div]

lemma coefficient_one (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    coefficient χ u lam he 1=1 := by
  rw [coefficient,OriginalTwistedHeckeRecurrence.coefficient_one,div_self h₁]

variable (μ : ℕ → ℝ)
  (hT : ∀ p : ℕ, ∀ hp : p.Prime, ∀ hpq : p.Coprime q,
    let : Fact p.Prime := ⟨hp⟩
    χ (p:ZMod q) • PrimeHeckeL2.operator p hpq χ u.val=(μ p:ℂ) • u.val)
include hT

/-- The unnormalized branch with rho(1)=0 vanishes on all positive indices after twisting. -/
theorem twisted_zero (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0)
    (n : ℕ) (hn : 0<n) : OriginalTwistedHeckeRecurrence.coefficient χ u lam he n=0 := by
  by_cases hnq : n.Coprime q
  · apply HeckePrimeRecursion.zero_of_one q (a := fun p => (μ p:ℂ))
      (f := OriginalTwistedHeckeRecurrence.coefficient χ u lam he) ?_ ?_ n hn hnq
    · intro p hp hpq k hk _
      let : Fact p.Prime := ⟨hp⟩
      exact OriginalTwistedHeckeRecurrence.recurrence χ u lam he p hpq (μ p) (hT p hp hpq) k hk
    · rwa [OriginalTwistedHeckeRecurrence.coefficient_one]
  · exact OriginalTwistedHeckeRecurrence.coefficient_bad χ u lam he hnq

/-- Zero rho(1) forces the actual untwisted coefficients to vanish at every positive good index. -/
theorem original_zero (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0)
    (n : ℕ) (hn : 0<n) (hnq : n.Coprime q) :
    OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=0 := by
  have hh := twisted_zero χ u lam he μ hT h₁ n hn
  change χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)=0 at hh
  exact (mul_eq_zero.mp hh).resolve_left (HeckeCharacterTwist.character_ne_zero χ hnq)

/-- Every positively indexed twisted Fourier series is zero in the vanishing branch. -/
theorem twisted_series_zero (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1=0)
    (weight : ℕ → ℂ) :
    (∑' n : ℕ, OriginalTwistedHeckeRecurrence.coefficient χ u lam he (n+1)*weight n)=0 := by
  simp only [twisted_zero χ u lam he μ hT h₁ _ (Nat.succ_pos _),zero_mul,tsum_zero]

/-- Genuine original eigen-equations, divided by rho(1), give the normalized prime recursion. -/
theorem recurrence (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q) (n : ℕ) (hn : 0<n) :
    (μ p:ℂ)*coefficient χ u lam he n=coefficient χ u lam he (p*n)+
      (if p ∣ n then coefficient χ u lam he (n/p) else 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have hh := OriginalTwistedHeckeRecurrence.recurrence χ u lam he p hpq (μ p) (hT p hp hpq) n hn
  unfold coefficient
  rw [← mul_div_assoc,hh,add_div]
  split_ifs <;> simp only [zero_div]

/-- Positive good normalized coefficients are real. -/
theorem coefficient_real (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    (n : ℕ) (hn : 0<n) : ((coefficient χ u lam he n).re:ℂ)=coefficient χ u lam he n := by
  by_cases hnq : n.Coprime q
  · exact HeckePrimeRecursion.ofReal_re q (fun p hp hpq k hk _ => recurrence χ u lam he μ hT p hp hpq k hk)
      (coefficient_one χ u lam he h₁) n hn hnq
  · rw [coefficient_bad χ u lam he hnq]
    rfl

/-- At a good prime the actual normalized coefficient equals the real normalized Hecke eigenvalue. -/
theorem coefficient_prime (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    (p : ℕ) (hp : p.Prime) (hpq : p.Coprime q) : coefficient χ u lam he p=(μ p:ℂ) := by
  have hh := recurrence χ u lam he μ hT p hp hpq 1 Nat.one_pos
  simpa only [coefficient_one χ u lam he h₁,mul_one,Nat.mul_one,ite_eq_right hp.not_dvd_one,add_zero] using hh.symm

/-- Actual normalized coefficients multiply on positive coprime indices, including bad indices. -/
theorem multiplicative (h₁ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0)
    (m n : ℕ) (hm : 0<m) (hn : 0<n) (hmn : m.Coprime n) :
    coefficient χ u lam he (m*n)=coefficient χ u lam he m*coefficient χ u lam he n := by
  by_cases hmq : m.Coprime q
  · by_cases hnq : n.Coprime q
    · exact HeckePrimeRecursion.multiplicative q
        (fun p hp hpq k hk _ => recurrence χ u lam he μ hT p hp hpq k hk)
        (coefficient_one χ u lam he h₁) m n hm hn hmq hnq hmn
    · rw [coefficient_bad χ u lam he hnq,coefficient_bad χ u lam he
        (fun h => hnq (Nat.coprime_mul_iff_left.mp h).2),mul_zero]
  · rw [coefficient_bad χ u lam he hmq,coefficient_bad χ u lam he
      (fun h => hmq (Nat.coprime_mul_iff_left.mp h).1),zero_mul]

end DirichletWeylBound.OriginalHeckeNormalization
