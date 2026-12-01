module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Commutator criteria from multiplicative relations

Small helper lemmas for exhibiting elements of `commutatorSet G` from relations of the form
`a * b = w * (b * a)`, plus an order-38 criterion used for the `p = 19` case.
-/

public section

namespace CFSG.LeanEval.Ore

attribute [local instance] commutatorElement

/-- If `a * b = w * (b * a)` then `⁅a, b⁆ = w`. -/
theorem commutator_eq_of_mul_eq {G : Type*} [Group G] {a b w : G} (h : a * b = w * (b * a)) :
    ⁅a, b⁆ = w := by
  rw [commutatorElement_def]
  calc a * b * a⁻¹ * b⁻¹ = w * (b * a) * a⁻¹ * b⁻¹ := by rw [h]
    _ = w := by group

/-- If `a * b = w * (b * a)` then `w` is a commutator. -/
theorem mem_commutatorSet_of_mul_eq {G : Type*} [Group G] {a b w : G}
    (h : a * b = w * (b * a)) : w ∈ commutatorSet G :=
  ⟨a, b, commutator_eq_of_mul_eq h⟩

/-- If `a * b = b * a * w` then `w` is a commutator. -/
theorem mem_commutatorSet_of_mul_eq_inv {G : Type*} [Group G] {a b w : G}
    (h : a * b = b * a * w) : w ∈ commutatorSet G :=
  ⟨a⁻¹, b⁻¹, by
    rw [commutatorElement_def, inv_inv, inv_inv]
    calc a⁻¹ * b⁻¹ * a * b = a⁻¹ * b⁻¹ * (a * b) := by group
      _ = w := by rw [h]; group⟩

/-- `w ^ 38 = 1`, `w ^ 2 ≠ 1` and `w ^ 19 ≠ 1` force `orderOf w = 38`. -/
theorem orderOf_eq_38 {G : Type*} [Group G] {w : G} (h : w ^ 38 = 1) (h2 : w ^ 2 ≠ 1)
    (h19 : w ^ 19 ≠ 1) : orderOf w = 38 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) h ?_
  intro p hp hpd
  have : p ∣ 2 * 19 := hpd
  rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h'
    subst this
    simpa using h19
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h'
    subst this
    simpa using h2

end CFSG.LeanEval.Ore
