module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimePrincipalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeFactorLoss
public import Mathlib.Data.Nat.Factorization.Induction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

/-- The remaining deep prime-field estimate. Its constant is uniform in the prime
and both nonprincipal characters. The even prime is handled separately. -/
def PrimeFieldCharacterSumBound (A : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ χ ψ : DirichletCharacter ℂ p, χ ≠ 1 → ψ ≠ 1 →
      ‖localCharacterSum χ ψ‖ ≤ A * (p : ℝ)

/-- The explicit prime-field input, the principal auxiliary case, and the even
case together bound every prime-modulus sum with primitive first character. -/
theorem norm_prime_localCharacterSum_le {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (p : ℕ) [Fact p.Prime]
    (χ ψ : DirichletCharacter ℂ p) (hχ : χ.IsPrimitive) :
    ‖localCharacterSum χ ψ‖ ≤ A * (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hA0 : 0 ≤ A := by linarith
  by_cases hp2 : p = 2
  · rw [localCharacterSum_eq_zero_of_even (by simp [hp2]) χ ψ, norm_zero]
    positivity
  have hχ1 : χ ≠ 1 := by
    intro h
    have hc := hχ
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hc
    exact hp.ne_one hc.symm
  by_cases hψ : ψ = 1
  · subst ψ
    apply (PrimePrincipal.norm_localCharacterSum_principal_le_two χ hχ1).trans
    exact hA.trans (le_mul_of_one_le_right hA0 (by exact_mod_cast hp.one_le))
  · exact hprime p hp2 χ ψ hχ1 hψ

/-- CRT induction assembles all prime and prime-square estimates for a cube-free
modulus. The only unproved input remains the explicit prime-field hypothesis. -/
theorem norm_localCharacterSum_le_primeFactor_pow {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) :
    ∀ (q : ℕ), q.IsCubeFree' → ∀ [NeZero q]
      (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖localCharacterSum χ ψ‖ ≤ A ^ q.primeFactors.card * (q : ℝ) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk hq
    have : Fact p.Prime := ⟨hp⟩
    have hk3 : k < 3 := by
      apply Nat.lt_of_not_ge
      intro h
      exact hq.prime_cube_not_dvd hp (pow_dvd_pow p h)
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [pow_one]
      intro _ χ ψ hχ
      simpa [hp.primeFactors] using norm_prime_localCharacterSum_le hA hprime p χ ψ hχ
    · intro _ χ ψ hχ
      have hcard : (p ^ 2).primeFactors.card = 1 := by
        rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.card_singleton]
      rw [hcard, pow_one]
      apply (PrimeSquare.norm_localCharacterSum_le_twice_prime_sq χ ψ hχ).trans
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  · intro hq
    exact (hq.ne_zero rfl).elim
  · intro _ _ χ ψ _
    simpa using norm_localCharacterSum_le χ ψ
  · intro a b ha hb hab hinda hindb hq _ χ ψ hχ
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    obtain ⟨hχa,hχb⟩ := CharacterCRT.factors_isPrimitive hab χ hχ
    have hqa := hq.of_dvd (a.dvd_mul_right b)
    have hqb := hq.of_dvd (b.dvd_mul_left a)
    have h1 := hinda hqa (CharacterCRT.leftFactor (ZMod.chineseRemainder hab) χ)
      (CharacterCRT.leftFactor (ZMod.chineseRemainder hab) ψ) hχa
    have h2 := hindb hqb (CharacterCRT.rightFactor (ZMod.chineseRemainder hab) χ)
      (CharacterCRT.rightFactor (ZMod.chineseRemainder hab) ψ) hχb
    rw [CharacterCRT.localCharacterSum_mul hab χ ψ, norm_mul]
    apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq
    rw [Nat.primeFactors_mul (NeZero.ne a) (NeZero.ne b),
      Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add, Nat.cast_mul]
    ring

/-- Conditional cube-free complete-sum estimate with every per-prime constant
absorbed into an arbitrarily small power of the modulus. -/
theorem cubeFree_localCharacterSum_bound_of_prime_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), q.IsCubeFree' → ∀ [NeZero q]
      (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖localCharacterSum χ ψ‖ ≤ C * (q : ℝ) ^ (1 + η) := by
  obtain ⟨C,hC,h⟩ := exists_primeFactor_loss A η (by linarith) hη
  refine ⟨C,hC,?_⟩
  intro q hq _ χ ψ hχ
  apply (norm_localCharacterSum_le_primeFactor_pow hA hprime q hq χ ψ hχ).trans
  calc
    A ^ q.primeFactors.card * (q : ℝ) ≤ (C * (q : ℝ) ^ η) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (h q (NeZero.ne q)) (Nat.cast_nonneg q)
    _ = C * (q : ℝ) ^ (1 + η) := by
      rw [Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)),
        Real.rpow_one]
      ring

end DirichletWeylBound
