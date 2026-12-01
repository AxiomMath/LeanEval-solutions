module

public import LeanEval.FiveTransitive.PattonCDef
public import LeanEval.FiveTransitive.PattonCCount
public import LeanEval.FiveTransitive.PattonCDual
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

variable {F : Type} [Field F] [Fintype F] {V : Type} [AddCommGroup V] [Module F V] [Finite V]

/-- **Node P-C (count lemma).** For a proper nonzero additive subgroup `A` of an `F`-space `V` of
dimension `n ≥ 2`, `|SL(V)·A| · [V : A] ≥ q (q^n - 1)/(q - 1)`. -/
theorem count_orbit (hV : 2 ≤ finrank F V) (A : AddSubgroup V) (h0 : A ≠ ⊥) (h1 : A ≠ ⊤) :
    Fintype.card F * (Fintype.card F ^ finrank F V - 1) ≤
      (Fintype.card F - 1) * ((slOrbit F A).ncard * A.index) := by
  classical
  by_cases hi : A.index ≤ Fintype.card F
  · exact count_small hV A h1 hi
  · push Not at hi
    apply count_large hV A h0
    obtain ⟨p, hpc⟩ := CharP.exists F
    haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨e, hp, hqe⟩ := FiniteField.card F p
    have hdvd : A.index ∣ Fintype.card F ^ finrank F V := ⟨Nat.card A, by
      rw [← card_mul_index_eq (F := F) A]; ring⟩
    rw [hqe, ← pow_mul] at hdvd
    obtain ⟨k, hk, hik⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [hik, hqe]
    rw [hqe, hik] at hi
    have hek : (e : ℕ) < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hi
    calc 2 * p ^ (e : ℕ) ≤ p * p ^ (e : ℕ) := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ ((e : ℕ) + 1) := by ring
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hek
    
end CFSG.Applications.LeanEval.FiveTransitive.Patton
