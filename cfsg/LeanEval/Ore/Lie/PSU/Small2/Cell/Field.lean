module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Field facts for the small-`q` cell adjustment (piece C1)

`σ x = x ^ q` on a field with `q²` elements: `σ` is not the identity; the norm takes a value `≠ 1`
when `q ≥ 3`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Polynomial

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {q : ℕ}

theorem exists_not_fixed (hσq : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) :
    ∃ x, σ x ≠ x := by
  classical
  haveI := Fintype.ofFinite K
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset K).val ⊆ (X ^ q - X : K[X]).roots := by
    intro x _
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K hq)]
    simp [← hσq, h x]
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK, FiniteField.X_pow_card_sub_X_natDegree_eq K hq] at this
  nlinarith

theorem exists_norm_ne_one (hσq : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) :
    ∃ x : K, x * σ x ≠ 1 ∧ x ≠ 0 := by
  classical
  haveI := Fintype.ofFinite K
  by_contra h
  push Not at h
  have hsub : ((Finset.univ : Finset K).erase 0).val ⊆ (X ^ (q + 1) - C 1 : K[X]).roots := by
    intro x hx
    have hx' : x ∈ ((Finset.univ : Finset K).erase 0) := hx
    have hx0 : x ≠ 0 := by simpa using hx'
    have hne : (X ^ (q + 1) - C 1 : K[X]) ≠ 0 := X_pow_sub_C_ne_zero (by omega) 1
    rw [Polynomial.mem_roots hne]
    have := h x
    by_cases h1 : x * σ x = 1
    · simp [IsRoot, pow_succ, hσq] at h1 ⊢
      rw [mul_comm]; exact sub_eq_zero.2 (by simpa [mul_comm] using h1)
    · exact absurd hx0 (by simpa [h1] using this)
  have := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    hK, natDegree_X_pow_sub_C] at this
  have h2 : q + 1 < q ^ 2 - 1 := by
    have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
    have : q ^ 2 = q * q := by ring
    omega
  omega

end CFSG.LeanEval.Ore.SUn.Small2
