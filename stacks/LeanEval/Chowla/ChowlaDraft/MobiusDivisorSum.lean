module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MonicDivisors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Möbius inversion on the finite carrier of monic polynomial divisors. -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F]

/-- A product of distinct monic irreducibles has precisely those normalized factors. -/
theorem normalizedFactors_prod_monic_irreducible (s : Finset F[X])
    (hs : ∀ p ∈ s, Irreducible p ∧ p.Monic) :
    normalizedFactors (∏ p ∈ s, p) = s.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  rw [normalizedFactors_prod_eq _ (fun p hp ↦ (hs p hp).1)]
  calc
    Multiset.map normalize s.val = Multiset.map id s.val := by
      apply Multiset.map_congr rfl
      intro p hp
      exact (hs p hp).2.normalize_eq_self
    _ = s.val := Multiset.map_id _

/-- A subset of the prime factors gives a squarefree monic divisor. -/
theorem primeSubsetProduct_mem {f : F[X]} (hf : f.Monic) (s : Finset F[X])
    (hs : s ⊆ (normalizedFactors f).toFinset) :
    (∏ p ∈ s, p).Monic ∧ (∏ p ∈ s, p) ∣ f ∧ Squarefree (∏ p ∈ s, p) := by
  classical
  have hprops (p) (hp : p ∈ s) : Irreducible p ∧ p.Monic := by
    have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
      (Multiset.mem_toFinset.mp (hs hp))
    exact ⟨h.1, h.2.1⟩
  have hm : (∏ p ∈ s, p).Monic :=
    Polynomial.monic_prod_of_monic s id (fun p hp ↦ (hprops p hp).2)
  have hn := normalizedFactors_prod_monic_irreducible s hprops
  refine ⟨hm, ?_, ?_⟩
  · apply (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hf.ne_zero).mpr
    rw [hn, Multiset.le_iff_subset s.nodup]
    intro p hp
    exact Multiset.mem_toFinset.mp (hs hp)
  · apply (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mpr
    rw [hn]
    exact s.nodup

/-- Squarefree monic divisors are indexed exactly by subsets of the prime factors. -/
noncomputable def squarefreeMonicDivisorsEquivPowerset {f : F[X]} (hf : f.Monic) :
    {a : monicDivisors f // Squarefree (a : F[X])} ≃
      ↥((normalizedFactors f).toFinset.powerset) := by
  classical
  exact {
    toFun := fun a ↦ ⟨(normalizedFactors (a.val : F[X])).toFinset,
      Finset.mem_powerset.mpr (fun p hp ↦ Multiset.mem_toFinset.mpr
        (Multiset.subset_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors
          a.val.prop.1.ne_zero hf.ne_zero).mp a.val.prop.2)
          (Multiset.mem_toFinset.mp hp)))⟩
    invFun := fun s ↦ ⟨⟨∏ p ∈ s.val, p,
      (primeSubsetProduct_mem hf s.val (Finset.mem_powerset.mp s.prop)).1,
      (primeSubsetProduct_mem hf s.val (Finset.mem_powerset.mp s.prop)).2.1⟩,
      (primeSubsetProduct_mem hf s.val (Finset.mem_powerset.mp s.prop)).2.2⟩
    left_inv := by
      intro a
      apply Subtype.ext
      apply Subtype.ext
      have hn := (squarefree_iff_nodup_normalizedFactors a.val.prop.1.ne_zero).mp a.prop
      change (normalizedFactors (a.val : F[X])).toFinset.prod id = (a.val : F[X])
      rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn,
        prod_normalizedFactors_eq a.val.prop.1.ne_zero, a.val.prop.1.normalize_eq_self]
    right_inv := by
      intro s
      apply Subtype.ext
      change (normalizedFactors (∏ p ∈ s.val, p)).toFinset = s.val
      rw [normalizedFactors_prod_monic_irreducible]
      · exact Finset.val_toFinset _
      · intro p hp
        have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
          (Multiset.mem_toFinset.mp ((Finset.mem_powerset.mp s.prop) hp))
        exact ⟨h.1, h.2.1⟩ }

/-- The Möbius value of a subset-product is its alternating subset sign. -/
theorem moebius_primeSubsetProduct {f : F[X]} (hf : f.Monic) (s : Finset F[X])
    (hs : s ⊆ (normalizedFactors f).toFinset) :
    moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  classical
  rw [(primeSubsetProduct_mem hf s hs).2.2.moebius_eq]
  congr 1
  have hn := normalizedFactors_prod_monic_irreducible s (fun p hp ↦ by
    have h := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
      (Multiset.mem_toFinset.mp (hs hp))
    exact ⟨h.1, h.2.1⟩)
  have hc := congrArg Multiset.card hn
  simpa only [normalizedFactors, Multiset.card_map, ← Finset.card_def] using hc

/-- Summing polynomial Möbius over all monic divisors gives the convolution unit. -/
theorem tsum_moebius_monicDivisors {f : F[X]} (hf : f.Monic) :
    (∑' a : monicDivisors f, moebius (a : F[X])) = if f = 1 then 1 else 0 := by
  classical
  have hsupport : Function.support (fun a : monicDivisors f ↦ moebius (a : F[X])) ⊆
      {a | Squarefree (a : F[X])} := by
    intro a ha
    by_contra hn
    exact ha (moebius_of_not_squarefree hn)
  calc
    (∑' a : monicDivisors f, moebius (a : F[X])) =
        ∑' a : {a : monicDivisors f // Squarefree (a : F[X])}, moebius (a.val : F[X]) :=
      (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset),
        moebius (∏ p ∈ s.val, p) :=
      ((squarefreeMonicDivisorsEquivPowerset hf).symm.tsum_eq
        (fun a ↦ moebius (a.val : F[X]))).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset), (-1 : ℤ) ^ s.val.card := by
      apply tsum_congr
      intro s
      exact moebius_primeSubsetProduct hf s.val (Finset.mem_powerset.mp s.prop)
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset, (-1 : ℤ) ^ s.card :=
      Finset.tsum_subtype (normalizedFactors f).toFinset.powerset
        (fun s : Finset F[X] ↦ (-1 : ℤ) ^ s.card)
    _ = if (normalizedFactors f).toFinset = ∅ then 1 else 0 :=
      Finset.sum_powerset_neg_one_pow_card
    _ = if f = 1 then 1 else 0 := by
      simp only [Multiset.toFinset_eq_empty, normalizedFactors_eq_zero_iff hf.ne_zero,
        hf.isUnit_iff]

end ChowlaAndTwinPrimeOverFqT
