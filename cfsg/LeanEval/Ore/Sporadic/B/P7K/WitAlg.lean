module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# P7K: from one commutator relation to all `x ^ a * r`

If an element `X` inverts `x` (of order dividing `7`), `r` commutes with `x`, and `X * C = C * X * r`,
then `x ^ a * r` is a commutator for every `a`.
-/

public section

attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P7K

/-- **Inverter trick.** If `X x = x⁻¹ X`, `r x = x r`, `x ^ 7 = 1` and `X C = C X r`, then
`x ^ a * r` is a commutator, for every `a` (witness `C * x ^ (-3a)`). -/
theorem pow_mul_mem_commutatorSet {G : Type*} [Group G] (x X C r : G) (h7 : x ^ 7 = 1)
    (hX : X * x = x⁻¹ * X) (hr : r * x = x * r) (hC : X * C = C * X * r) (a : ℕ) :
    x ^ a * r ∈ commutatorSet G := by
  have h1 : X⁻¹ * x⁻¹ * X = x := by
    calc X⁻¹ * x⁻¹ * X = X⁻¹ * (x⁻¹ * X) := by group
      _ = X⁻¹ * (X * x) := by rw [hX]
      _ = x := by group
  have hX' : X⁻¹ * x * X = x⁻¹ := by
    calc X⁻¹ * x * X = (X⁻¹ * x⁻¹ * X)⁻¹ := by group
      _ = x⁻¹ := by rw [h1]
  have hn : ∀ n : ℕ, X⁻¹ * x ^ n * X = (x ^ n)⁻¹ := fun n => by
    have := conj_pow (a := X⁻¹) (b := x) (i := n)
    rw [inv_inv] at this
    rw [← this, hX', inv_pow]
  have hrc : Commute r (x ^ (3 * a)) := (show Commute r x from hr).pow_right _
  have hCX : C⁻¹ * X * C = X * r := by
    calc C⁻¹ * X * C = C⁻¹ * (X * C) := by group
      _ = C⁻¹ * (C * X * r) := by rw [hC]
      _ = X * r := by group
  have hxa : (x ^ (3 * a))⁻¹ * (x ^ (3 * a))⁻¹ = x ^ a := by
    have h1 : x ^ (6 * a) * x ^ a = 1 := by
      rw [← pow_add, show 6 * a + a = 7 * a by ring, pow_mul, h7, one_pow]
    have h2 : (x ^ (3 * a))⁻¹ * (x ^ (3 * a))⁻¹ = (x ^ (6 * a))⁻¹ := by
      rw [← mul_inv_rev, ← pow_add, show 3 * a + 3 * a = 6 * a by ring]
    rw [h2]
    exact inv_eq_of_mul_eq_one_right h1
  refine ⟨X⁻¹, (C * (x ^ (3 * a))⁻¹)⁻¹, ?_⟩
  calc ⁅X⁻¹, (C * (x ^ (3 * a))⁻¹)⁻¹⁆
      = X⁻¹ * x ^ (3 * a) * (C⁻¹ * X * C) * (x ^ (3 * a))⁻¹ := by
        rw [commutatorElement_def]; group
    _ = X⁻¹ * x ^ (3 * a) * (X * r) * (x ^ (3 * a))⁻¹ := by rw [hCX]
    _ = (X⁻¹ * x ^ (3 * a) * X) * r * (x ^ (3 * a))⁻¹ := by group
    _ = (x ^ (3 * a))⁻¹ * r * (x ^ (3 * a))⁻¹ := by rw [hn]
    _ = (x ^ (3 * a))⁻¹ * (x ^ (3 * a))⁻¹ * r := by
        rw [mul_assoc, (hrc.inv_right).eq, ← mul_assoc]
    _ = x ^ a * r := by rw [hxa]

end CFSG.LeanEval.Ore.P7K
