module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.Card

/-!
# Polynomial avoidance over finite fields (shared by the Gauss-step iterations)

* `exists_common_nonroot`: finitely many nonzero polynomials over a finite field `F` with total
  degree `< |F|` have a common non-root.
* `exists_notMem_finset`: a finset smaller than `F` misses some element.
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

open Polynomial

theorem exists_notMem_finset {F : Type*} [Finite F] (S : Finset F) (h : S.card < Nat.card F) :
    ∃ w, w ∉ S := by
  classical
  by_contra hcon
  push Not at hcon
  haveI := Fintype.ofFinite F
  have : (Finset.univ : Finset F) ⊆ S := fun w _ => hcon w
  have h2 := Finset.card_le_card this
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  omega

/-- A finite family of nonzero polynomials with total degree `< |F|` has a common non-root. -/
theorem exists_common_nonroot {F : Type*} [Field F] [Finite F] {ι : Type*} (s : Finset ι)
    (P : ι → F[X]) (hne : ∀ i ∈ s, P i ≠ 0) (hdeg : (∑ i ∈ s, (P i).natDegree) < Nat.card F) :
    ∃ w : F, ∀ i ∈ s, (P i).eval w ≠ 0 := by
  classical
  have hprod : (∏ i ∈ s, P i) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hd : (∏ i ∈ s, P i).natDegree = ∑ i ∈ s, (P i).natDegree := natDegree_prod _ _ hne
  have hcard : (∏ i ∈ s, P i).roots.toFinset.card < Nat.card F :=
    (Multiset.toFinset_card_le _).trans_lt
      ((card_roots' _).trans_lt (hd ▸ hdeg))
  obtain ⟨w, hw⟩ := exists_notMem_finset _ hcard
  refine ⟨w, fun i hi => fun h0 => hw ?_⟩
  rw [Multiset.mem_toFinset, mem_roots hprod, IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero hi h0

end CFSG.LeanEval.Ore.GaussAbstract
