module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# `PicH4Alg`: a commutative-algebra lemma for the multiplicity computation of `H4`
-/

@[expose] public noncomputable section

namespace KLOS.Lsim

/-- In a UFD, if every prime divisor of `a ≠ 0` is an associate of the prime `e`, then `a` is a unit
times a power of `e`. -/
theorem exists_eq_pow_mul_unit_of_forall_prime_dvd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (a e : A) (ha : a ≠ 0) (he : Prime e)
    (h : ∀ q : A, Prime q → q ∣ a → e ∣ q) : ∃ (k : ℕ) (u : A), IsUnit u ∧ a = e ^ k * u := by
  obtain ⟨k, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor ha he.irreducible
  refine ⟨k, b, ?_, rfl⟩
  by_contra hu
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at ha
  obtain ⟨q, hq, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0
  have hqp : Prime q := hq.prime
  exact hb ((h q hqp (Dvd.dvd.mul_left hqb _)).trans hqb)

end KLOS.Lsim

end
