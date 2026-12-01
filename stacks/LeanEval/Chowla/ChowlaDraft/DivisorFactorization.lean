module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MonicDivisors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact divisor counts and degree sums from normalized prime multiplicities. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- A submultiset of normalized prime factors has exactly those normalized factors. -/
theorem normalizedFactors_submultiset_prod {f : F[X]} (hf : f ≠ 0)
    {s : Multiset F[X]} (hs : s ≤ normalizedFactors f) :
    normalizedFactors s.prod = s := by
  have hprops (P) (hP : P ∈ s) : Irreducible P ∧ P.Monic := by
    have h := (Polynomial.mem_normalizedFactors_iff hf).mp
      (Multiset.subset_of_le hs hP)
    exact ⟨h.1, h.2.1⟩
  rw [normalizedFactors_prod_eq _ (fun P hP ↦ (hprops P hP).1)]
  calc
    s.map normalize = s.map id := by
      apply Multiset.map_congr rfl
      intro P hP
      exact (hprops P hP).2.normalize_eq_self
    _ = s := Multiset.map_id _

/-- Monic divisors correspond bijectively to submultisets of the normalized factors. -/
noncomputable def monicDivisorsEquivSubmultisets {f : F[X]} (hf : f ≠ 0) :
    monicDivisors f ≃ ↥(Finset.Iic (normalizedFactors f)) where
  toFun a := ⟨normalizedFactors (a : F[X]), Finset.mem_Iic.mpr
    ((dvd_iff_normalizedFactors_le_normalizedFactors a.prop.1.ne_zero hf).mp a.prop.2)⟩
  invFun s := by
    have hs := Finset.mem_Iic.mp s.prop
    have hm : s.val.prod.Monic := by
      simpa only [Multiset.map_id] using Polynomial.monic_multiset_prod_of_monic s.val id
        (fun P hP ↦ ((Polynomial.mem_normalizedFactors_iff hf).mp
          (Multiset.subset_of_le hs hP)).2.1)
    exact ⟨s.val.prod, hm,
      (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hf).mpr
        ((normalizedFactors_submultiset_prod hf hs).symm ▸ hs)⟩
  left_inv a := by
    apply Subtype.ext
    exact (prod_normalizedFactors_eq a.prop.1.ne_zero).trans a.prop.1.normalize_eq_self
  right_inv s := by
    apply Subtype.ext
    exact normalizedFactors_submultiset_prod hf (Finset.mem_Iic.mp s.prop)

/-- The divisor-count product formula is valid over every field. -/
theorem card_monicDivisors_eq_prod {f : F[X]} (hf : f ≠ 0) :
    Nat.card (monicDivisors f) =
      ∏ P ∈ (normalizedFactors f).toFinset, ((normalizedFactors f).count P + 1) := by
  rw [Nat.card_congr (monicDivisorsEquivSubmultisets hf), Nat.card_eq_fintype_card,
    Fintype.card_coe, Multiset.card_Iic]

/-- Multiplicity-weighted prime degrees sum to the degree of the polynomial. -/
theorem sum_count_mul_natDegree {f : F[X]} (hf : f ≠ 0) :
    (∑ P ∈ (normalizedFactors f).toFinset,
      (normalizedFactors f).count P * P.natDegree) = f.natDegree := by
  calc
    _ = ((normalizedFactors f).map Polynomial.natDegree).sum := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        (Finset.sum_multiset_map_count (normalizedFactors f) Polynomial.natDegree).symm
    _ = (normalizedFactors f).prod.natDegree :=
      (Polynomial.natDegree_multiset_prod_of_monic _ (fun P hP ↦
        ((Polynomial.mem_normalizedFactors_iff hf).mp hP).2.1)).symm
    _ = f.natDegree := by rw [prod_normalizedFactors_eq hf, Polynomial.natDegree_normalize]

end ChowlaAndTwinPrimeOverFqT
