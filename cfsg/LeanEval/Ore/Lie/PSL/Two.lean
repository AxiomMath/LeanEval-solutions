module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Polynomial.Roots
public import CFSG.GroupTheory.NonabelianSimpleOrderSixty
public import LeanEval.Ore.Lie.PSL.TwoAux

/-!
# `PSL_2(K)`

`ore_PSL_two`: every element of `PSL_2(K)` is a commutator.  Explicit
commutator formulae and cyclic-matrix conjugacy from `PSL.TwoAux` cover large fields; for
small fields the order bound for non-abelian simple groups (`NonabelianSimpleOrderSixty`) is used.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

private lemma card_sl2 (K : Type) [Field K] [Finite K] :
    Nat.card (SpecialLinearGroup (Fin 2) K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  let := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card, show Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) by rw [Nat.mul_sub_one, sq], ← mul_assoc,
    Nat.mul_div_cancel _ (by omega), mul_comm]

private lemma exists_unit_sq_ne_one (K : Type) [Field K] [Finite K] (h : 4 ≤ Nat.card K) :
    ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have := Fintype.ofFinite K
  set p : Polynomial K := Polynomial.X ^ 3 - Polynomial.X with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have := congrArg (fun q => Polynomial.coeff q 3) h0
    simp [hp, Polynomial.coeff_X] at this
  have hdeg : p.natDegree ≤ 3 := by rw [hp]; compute_degree
  have hsub : (Finset.univ : Finset K) ⊆ p.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    by_cases hx : x = 0
    · subst hx; simp [hp]
    · have h2 := hcon x hx
      simp only [hp, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination x * h2
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le p.roots
  have h3 := Polynomial.card_roots' p
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  omega

/-- Ore's conjecture for `PSL_2(K)`: every element of the projective special linear group of degree two over a finite field is a commutator. -/
theorem ore_PSL_two (K : Type) [Field K] [Finite K]
    [IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K)] (hnc : ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K)) :
    commutatorSet (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) = Set.univ := by
  have hK : 4 ≤ Nat.card K := by
    by_contra hlt
    push Not at hlt
    have hnc' : ∃ x y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K, x * y ≠ y * x := by
      by_contra hcon
      push Not at hcon
      exact hnc ⟨⟨hcon⟩⟩
    have h60 := CFSG.GroupTheory.nonabelian_simple_order_at_least_sixty
      (G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) inferInstance hnc'
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hle : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) ≤
        Nat.card (SpecialLinearGroup (Fin 2) K) :=
      Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
    rw [card_sl2] at hle
    interval_cases hc : Nat.card K <;> omega
  obtain ⟨a, ha, ha2⟩ := exists_unit_sq_ne_one K hK
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases hg : g.1 0 1 ≠ 0 ∨ g.1 1 0 ≠ 0 ∨ g.1 0 0 ≠ g.1 1 1
  · obtain ⟨A, B, h⟩ := mem_commutatorSet_of_nonscalar a ha ha2 g hg
    refine ⟨(A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K), B, ?_⟩
    rw [commutatorElement_def, ← h]
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  · push Not at hg
    obtain ⟨h01, h10, h00⟩ := hg
    have hc : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) = 1 := by
      rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨g.1 0 0, ?_, ?_⟩
      · have := g.2
        rw [det_fin_two, h01, h10, ← h00] at this
        simpa [sq] using (by linear_combination this : g.1 0 0 * g.1 0 0 = 1)
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
    refine ⟨1, 1, ?_⟩
    rw [hc]
    simp

end CFSG.LeanEval.Ore
