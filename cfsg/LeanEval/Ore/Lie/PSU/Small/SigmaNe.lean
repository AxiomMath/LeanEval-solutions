module

public import LeanEval.Ore.Lie.PSU.Small.Transfer

/-!
# PSU: Frobenius is non-trivial

`exists_ne_of_frobenius`: if `σ x = x^q` for all `x` in a field with `q²` elements and `q ≥ 3`, then `σ` moves some element.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

theorem exists_ne_of_frobenius {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2)
    (hq : 3 ≤ q) : ∃ x, σ x ≠ x := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite K
  open Polynomial in
  have hne0 : (X ^ q - X : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.natDegree) h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    simp at this; omega
  open Polynomial in
  have hsub : (Finset.univ : Finset K) ⊆ (X ^ q - X : K[X]).roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]
    have := hcon x
    rw [hσ x] at this
    simp [Polynomial.IsRoot, this]
  have hc := Finset.card_le_card hsub
  open Polynomial in
  have h2 : (X ^ q - X : K[X]).roots.toFinset.card ≤ q := by
    calc _ ≤ (X ^ q - X : K[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ q - X : K[X]).natDegree := Polynomial.card_roots' _
      _ = q := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]; simp
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK] at hc
  nlinarith

end CFSG.LeanEval.Ore.SUn
