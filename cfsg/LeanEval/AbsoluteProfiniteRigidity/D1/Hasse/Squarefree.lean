module

public import LeanEval.AbsoluteProfiniteRigidity.D1.CoefficientRings
public import LeanEval.AbsoluteProfiniteRigidity.D1.Hasse.PID
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# HAS: square-class representatives

Blueprint node HAS (auxiliary). Writes every nonzero element as a squarefree element times a square. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- Over a UFD, every nonzero `m` is a squarefree element times a nonzero square. -/
theorem exists_sqfree_mul_sq_aux {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (m : R) (hm : m ≠ 0) : ∃ (a' t : R), Squarefree a' ∧ t ≠ 0 ∧ m = a' * t ^ 2 := by
  induction m using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hm
  | h₂ u hu => exact ⟨u, 1, hu.squarefree, one_ne_zero, by simp⟩
  | h₃ a p ha hp ih =>
    have ha0 : a ≠ 0 := fun h => hm (by simp [h])
    obtain ⟨a', t, hsq, ht, rfl⟩ := ih ha0
    by_cases hd : p ∣ a'
    · obtain ⟨c, rfl⟩ := hd
      exact ⟨c, p * t, hsq.of_mul_right, mul_ne_zero hp.ne_zero ht, by ring⟩
    · refine ⟨p * a', t, ?_, ht, by ring⟩
      rw [squarefree_mul_iff]
      exact ⟨(hp.irreducible.isRelPrime_iff_not_dvd).2 hd, hp.squarefree, hsq⟩

/-- Square-class representatives: every nonzero `a ∈ ℚ(√-3)` is a square times a squarefree nonzero
element of `ℤ[ω]` (PID/UFD: clear denominators by multiplying by a square, then divide out the
square part of the numerator). -/
theorem exists_sqfree_rep (a : KK) (ha : a ≠ 0) :
    ∃ (a' : 𝓞) (s : KK), a' ≠ 0 ∧ Squarefree a' ∧ s ≠ 0 ∧ a = (a' : KK) * s ^ 2 := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors 𝓞) a
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply ha
    rw [← hnd]; simp
  obtain ⟨a', t, hsq, ht, hm⟩ := exists_sqfree_mul_sq_aux (n * d) (mul_ne_zero hn0 hd0)
  have hdK : (algebraMap 𝓞 KK d) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝓞 KK)).2 hd0
  have htK : (algebraMap 𝓞 KK t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective 𝓞 KK)).2 ht
  have ha' : a' ≠ 0 := by
    rintro rfl
    simp at hm
    rcases hm with h | h <;> contradiction
  refine ⟨a', algebraMap 𝓞 KK t / algebraMap 𝓞 KK d, ha', hsq, div_ne_zero htK hdK, ?_⟩
  rw [← hnd, IsFractionRing.mk'_eq_div]
  have hm' : (algebraMap 𝓞 KK n) * algebraMap 𝓞 KK d
      = algebraMap 𝓞 KK a' * algebraMap 𝓞 KK t ^ 2 := by
    rw [← map_mul, hm]; simp
  field_simp
  linear_combination hm'

end AbsoluteProfiniteRigidity.Submission.D1
