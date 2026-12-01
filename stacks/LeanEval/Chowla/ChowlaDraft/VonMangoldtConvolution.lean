module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MobiusDivisorSum
public import LeanEval.Chowla.ChowlaDraft.VonMangoldt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Von Mangoldt as a Möbius convolution

The polynomial von Mangoldt function is the Möbius convolution with complementary degree, proved via an alternating-sum cancellation over subsets.
-/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

/-- Pairing subsets by one distinguished element cancels an affine subset weight. -/
theorem sum_powerset_alternating_affine_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι)
    (ha : a ∉ s) (w : ι → ℤ) (D : ℤ) :
    (∑ u ∈ (insert a s).powerset, (-1 : ℤ) ^ u.card * (D - ∑ i ∈ u, w i)) =
      if s = ∅ then w a else 0 := by
  classical
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  calc
    (∑ u ∈ s.powerset,
        ((-1 : ℤ) ^ u.card * (D - ∑ i ∈ u, w i) +
          (-1 : ℤ) ^ (insert a u).card * (D - ∑ i ∈ insert a u, w i))) =
        ∑ u ∈ s.powerset, (-1 : ℤ) ^ u.card * w a := by
      apply Finset.sum_congr rfl
      intro u hu
      have hau : a ∉ u := fun h ↦ ha ((Finset.mem_powerset.mp hu) h)
      rw [Finset.card_insert_of_notMem hau, Finset.sum_insert hau, pow_succ]
      ring
    _ = (∑ u ∈ s.powerset, (-1 : ℤ) ^ u.card) * w a := (Finset.sum_mul _ _ _).symm
    _ = if s = ∅ then w a else 0 := by
      rw [Finset.sum_powerset_neg_one_pow_card]
      split_ifs <;> simp

/-- The alternating sum of affine subset weights is supported on sets of size at most one. -/
theorem sum_powerset_alternating_affine {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℤ) (D : ℤ) :
    (∑ u ∈ s.powerset, (-1 : ℤ) ^ u.card * (D - ∑ i ∈ u, w i)) =
      if s = ∅ then D else if s.card = 1 then ∑ i ∈ s, w i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_powerset_alternating_affine_insert s a ha]
      by_cases hs : s = ∅
      · subst s
        simp
      · have hc : (insert a s).card ≠ 1 := by
          rw [Finset.card_insert_of_notMem ha]
          have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
          omega
        simp [hs, hc]

variable {F : Type*} [Field F]

/-- Exact division converts complementary degrees to an integer difference. -/
theorem natDegree_div_eq_sub_int {f a : F[X]} (hf : f.Monic) (ha : a.Monic) (had : a ∣ f) :
    ((f / a).natDegree : ℤ) = (f.natDegree : ℤ) - a.natDegree := by
  have hn := natDegree_add_monicDivisorComplement hf (⟨a, ha, had⟩ : monicDivisors f)
  have hz : (a.natDegree : ℤ) + (f / a).natDegree = f.natDegree := by
    exact_mod_cast hn
  omega

/-- For a squarefree divisor, the complementary degree subtracts the selected prime degrees. -/
theorem natDegree_div_primeSubsetProduct_int {f : F[X]} (hf : f.Monic)
    (s : Finset F[X]) (hs : s ⊆ (normalizedFactors f).toFinset) :
    ((f / ∏ p ∈ s, p).natDegree : ℤ) =
      (f.natDegree : ℤ) - ∑ p ∈ s, (p.natDegree : ℤ) := by
  have hprops := primeSubsetProduct_mem hf s hs
  have hdeg : (∏ p ∈ s, p).natDegree = ∑ p ∈ s, p.natDegree :=
    Polynomial.natDegree_prod_of_monic s id (fun p hp ↦ by
      exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
        (Multiset.mem_toFinset.mp (hs hp))).2.1)
  simpa only [hdeg, Nat.cast_sum] using
    natDegree_div_eq_sub_int hf hprops.1 hprops.2.1

/-- Polynomial von Mangoldt is the exact Möbius convolution with complementary degree. -/
theorem vonMangoldt_eq_tsum_moebius_mul_natDegree_div {f : F[X]} (hf : f.Monic) :
    (vonMangoldt f : ℤ) =
      ∑' a : monicDivisors f, moebius (a : F[X]) * ((f / (a : F[X])).natDegree : ℤ) := by
  classical
  have hsupport : Function.support (fun a : monicDivisors f ↦
      moebius (a : F[X]) * ((f / (a : F[X])).natDegree : ℤ)) ⊆
      {a | Squarefree (a : F[X])} := by
    intro a ha
    by_contra hn
    apply ha
    change moebius (a : F[X]) * ((f / (a : F[X])).natDegree : ℤ) = 0
    rw [moebius_of_not_squarefree hn, zero_mul]
  symm
  calc
    (∑' a : monicDivisors f, moebius (a : F[X]) * ((f / (a : F[X])).natDegree : ℤ)) =
        ∑' a : {a : monicDivisors f // Squarefree (a : F[X])},
          moebius (a.val : F[X]) * ((f / (a.val : F[X])).natDegree : ℤ) :=
      by
        exact (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset),
        moebius (∏ p ∈ s.val, p) * ((f / ∏ p ∈ s.val, p).natDegree : ℤ) :=
      by
        exact ((squarefreeMonicDivisorsEquivPowerset hf).symm.tsum_eq
          (fun a : {a : monicDivisors f // Squarefree (a : F[X])} ↦
            moebius (a.val : F[X]) * ((f / (a.val : F[X])).natDegree : ℤ))).symm
    _ = ∑' s : ↥((normalizedFactors f).toFinset.powerset),
        (-1 : ℤ) ^ s.val.card * ((f.natDegree : ℤ) - ∑ p ∈ s.val, (p.natDegree : ℤ)) := by
      apply tsum_congr
      intro s
      rw [moebius_primeSubsetProduct hf s.val (Finset.mem_powerset.mp s.prop),
        natDegree_div_primeSubsetProduct_int hf s.val (Finset.mem_powerset.mp s.prop)]
    _ = ∑ s ∈ (normalizedFactors f).toFinset.powerset,
        (-1 : ℤ) ^ s.card * ((f.natDegree : ℤ) - ∑ p ∈ s, (p.natDegree : ℤ)) :=
      Finset.tsum_subtype (normalizedFactors f).toFinset.powerset
        (fun s : Finset F[X] ↦ (-1 : ℤ) ^ s.card * ((f.natDegree : ℤ) - ∑ p ∈ s, (p.natDegree : ℤ)))
    _ = (if (normalizedFactors f).toFinset = ∅ then (f.natDegree : ℤ)
        else if (normalizedFactors f).toFinset.card = 1 then
          ∑ p ∈ (normalizedFactors f).toFinset, (p.natDegree : ℤ) else 0) :=
      sum_powerset_alternating_affine (normalizedFactors f).toFinset
        (fun p : F[X] ↦ (p.natDegree : ℤ)) (f.natDegree : ℤ)
    _ = (vonMangoldt f : ℤ) := by
      by_cases hs : (normalizedFactors f).toFinset = ∅
      · have hf1 : f = 1 := hf.isUnit_iff.mp
          ((normalizedFactors_eq_zero_iff hf.ne_zero).mp (Multiset.toFinset_eq_empty.mp hs))
        subst f
        simp
      · by_cases hc : (normalizedFactors f).toFinset.card = 1
        · rw [if_neg hs, if_pos hc]
          unfold vonMangoldt
          rw [if_pos hc]
          push_cast
          rfl
        · rw [if_neg hs, if_neg hc]
          unfold vonMangoldt
          rw [if_neg hc]
          rfl

end ChowlaAndTwinPrimeOverFqT
