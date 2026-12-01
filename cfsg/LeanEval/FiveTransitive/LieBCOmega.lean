module

public import LeanEval.FiveTransitive.LieBCCC
public import LeanEval.FiveTransitive.LieBCOmegaClass
public import LeanEval.FiveTransitive.LieBCSp

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

theorem two_ne_zero_of_card {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = p ^ f) (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  letI : Fintype K := Fintype.ofFinite K
  have hc : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h
  obtain ⟨m, hm⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card] at hK
  have hdvd : p ∣ 2 ^ (m : ℕ) := by
    have : p ∣ p ^ f := dvd_pow_self p (by omega)
    rw [← hK, hm.2] at this
    exact this
  have : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

end CFSG.Applications.LeanEval.FiveTransitive
