module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Fintype.Card

/-!
# `ree4_h2`: avoiding the zero set of a nonzero polynomial in two variables

`Polynomial (Polynomial K)` is `K[X][Y]`; its value at `(a, b)` is `(P.map (evalRingHom a)).eval b`.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K : Type} [Field K] [Finite K]

/-- A nonzero `P ∈ K[X][Y]` with `Y`-degree `≤ d₂` and all coefficients of degree `≤ d₁` has
a non-root `(a, b)` different from any prescribed point, when `|K| > d₁ + d₂ + 1`. -/
theorem exists_nonroot_two (P : (Polynomial K)[X]) (hP : P ≠ 0) {d₁ d₂ : ℕ}
    (h2 : P.natDegree ≤ d₂) (h1 : ∀ i, (P.coeff i).natDegree ≤ d₁)
    (hK : d₁ + d₂ + 1 < Nat.card K) (p₀ : K × K) :
    ∃ a b : K, (a, b) ≠ p₀ ∧ ((P.map (evalRingHom a)).eval b) ≠ 0 := by
  classical
  have exists_out : ∀ S : Finset K, S.card < Nat.card K → ∃ w, w ∉ S := by
    intro S hS
    by_contra hcon
    push Not at hcon
    haveI := Fintype.ofFinite K
    have : (Finset.univ : Finset K) ⊆ S := fun w _ => hcon w
    have h2 := Finset.card_le_card this
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
    omega
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (Polynomial.ext fun n => by simpa using hcon n)
  set c := P.coeff i with hc
  have hcard : (c.roots.toFinset ∪ {p₀.1}).card < Nat.card K := by
    refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans ?_) (by omega : d₁ + 1 < Nat.card K)
    have := (Multiset.toFinset_card_le c.roots).trans ((card_roots' c).trans (h1 i))
    simp only [Finset.card_singleton]
    omega
  obtain ⟨a, ha⟩ := exists_out _ hcard
  have ha1 : a ≠ p₀.1 := fun e => ha (by simp [e])
  have hca : c.eval a ≠ 0 := fun e => ha (by
    simp only [Finset.mem_union, Multiset.mem_toFinset]; left
    exact (mem_roots hi).2 e)
  have hQ : P.map (evalRingHom a) ≠ 0 := by
    intro h0
    apply hca
    have := congrArg (fun R => R.coeff i) h0
    simpa [coeff_map, hc] using this
  have hQd : (P.map (evalRingHom a)).natDegree ≤ d₂ := natDegree_map_le.trans h2
  have hcard2 : (P.map (evalRingHom a)).roots.toFinset.card < Nat.card K :=
    lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hQd))
      (by omega : d₂ < Nat.card K)
  obtain ⟨b, hb⟩ := exists_out _ hcard2
  refine ⟨a, b, fun e => ha1 (by simpa using congrArg Prod.fst e), fun e => hb ?_⟩
  simp only [Multiset.mem_toFinset]
  exact (mem_roots hQ).2 e

end CFSG.LeanEval.Ore
