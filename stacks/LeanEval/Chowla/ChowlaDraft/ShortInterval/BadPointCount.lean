module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Counting the bad points (end of the proof of Sawin–Shusterman, Theorem 2.1)

W. Sawin and M. Shusterman, *On the Chowla and twin primes conjectures over `𝔽_q[T]`*, §2.

For a split squarefree `g` of degree `m` with a root `α`, and `f`, `t`, the polynomials `h` with
`deg h < t` and `t < deg gcd (f + h) g` satisfy `∑ binom (deg gcd (f+h) g - 1, t) ≤ binom (m-1, t)`.
Here `gcd` is `EuclideanDomain.gcd`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The roots of a split squarefree polynomial are pairwise distinct. -/
theorem nodup_roots_of_squarefree_of_splits {g : K[X]} (hg : Squarefree g) (hs : g.Splits) :
    g.roots.Nodup := by
  classical
  have hg0 : g ≠ 0 := hg.ne_zero
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hlt
  push Not at hlt
  rw [count_roots] at hlt
  have hdvd : (X - C a) ^ 2 ∣ g := (le_rootMultiplicity_iff hg0).1 hlt
  exact not_isUnit_X_sub_C a (hg _ (by rw [← sq]; exact hdvd))

/-- Each `h` of degree `< t` determines a set of roots of `g` (other than `α`) of common zeros of
`f + h` and `g`. -/
theorem sum_choose_gcd_le_choose {g : K[X]} {m : ℕ} (hgsq : Squarefree g) (hgm : g.natDegree = m)
    (hsplit : g.roots.card = m) {α : K} (hα : g.IsRoot α) (f : K[X]) (t : ℕ)
    (S : Finset K[X]) (hS : ∀ h ∈ S, h.degree < t ∧ t < (EuclideanDomain.gcd (f + h) g).natDegree) :
    ∑ h ∈ S, ((EuclideanDomain.gcd (f + h) g).natDegree - 1).choose t ≤ (m - 1).choose t := by
  have hg0 : g ≠ 0 := hgsq.ne_zero
  have hgs : g.Splits := splits_iff_card_roots.2 (hsplit.trans hgm.symm)
  have hnd : g.roots.Nodup := nodup_roots_of_squarefree_of_splits hgsq hgs
  set U : Finset K := g.roots.toFinset.erase α with hU
  have hUcard : U.card = m - 1 := by
    rw [hU, Finset.card_erase_of_mem (by simpa [hg0] using hα), Multiset.toFinset_card_of_nodup hnd,
      hsplit]
  -- the root set attached to `h`
  let R : K[X] → Finset K := fun h => (EuclideanDomain.gcd (f + h) g).roots.toFinset.erase α
  have hDdvd : ∀ h, EuclideanDomain.gcd (f + h) g ∣ g := fun h => EuclideanDomain.gcd_dvd_right _ _
  have hD0 : ∀ h, EuclideanDomain.gcd (f + h) g ≠ 0 := fun h h0 => hg0 (zero_dvd_iff.1 (h0 ▸ hDdvd h))
  have hRU : ∀ h, R h ⊆ U := by
    intro h β hβ
    rw [Finset.mem_erase] at hβ ⊢
    refine ⟨hβ.1, ?_⟩
    rw [Multiset.mem_toFinset] at hβ ⊢
    exact Multiset.subset_of_le (Polynomial.roots.le_of_dvd hg0 (hDdvd h)) hβ.2
  have hRcard : ∀ h, (EuclideanDomain.gcd (f + h) g).natDegree - 1 ≤ (R h).card := by
    intro h
    have hsD : (EuclideanDomain.gcd (f + h) g).Splits := hgs.of_dvd hg0 (hDdvd h)
    have hndD : (EuclideanDomain.gcd (f + h) g).roots.Nodup :=
      Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hg0 (hDdvd h)) hnd
    have h1 : (EuclideanDomain.gcd (f + h) g).roots.toFinset.card = (EuclideanDomain.gcd (f + h) g).natDegree := by
      rw [Multiset.toFinset_card_of_nodup hndD, ← hsD.natDegree_eq_card_roots]
    have := Finset.pred_card_le_card_erase (s := (EuclideanDomain.gcd (f + h) g).roots.toFinset) (a := α)
    change _ ≤ ((EuclideanDomain.gcd (f + h) g).roots.toFinset.erase α).card
    omega
  have hRroot : ∀ h β, β ∈ R h → (f + h).eval β = 0 := by
    intro h β hβ
    rw [Finset.mem_erase, Multiset.mem_toFinset, mem_roots (hD0 h)] at hβ
    obtain ⟨c, hc⟩ := (EuclideanDomain.gcd_dvd_left (f + h) g)
    have := congrArg (eval β) hc
    rw [eval_mul, hβ.2, zero_mul] at this
    exact this
  calc ∑ h ∈ S, ((EuclideanDomain.gcd (f + h) g).natDegree - 1).choose t
      ≤ ∑ h ∈ S, ((R h).powersetCard t).card := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose _ (hRcard h)
    _ = (S.biUnion fun h => (R h).powersetCard t).card := by
        symm
        refine Finset.card_biUnion fun h hh h' hh' hne => ?_
        rw [Function.onFun, Finset.disjoint_left]
        intro A hA hA'
        rw [Finset.mem_powersetCard] at hA hA'
        apply hne
        by_contra hne'
        have hz : h - h' = 0 := by
          refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A (fun β hβ => ?_) ?_
          · have e1 := hRroot h β (hA.1 hβ)
            have e2 := hRroot h' β (hA'.1 hβ)
            simp only [eval_add] at e1 e2
            simp only [eval_sub]
            linear_combination e1 - e2
          · rw [hA.2]
            have hd : (h - h').degree < t :=
              lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hS h hh).1 (hS h' hh').1)
            exact (natDegree_lt_iff_degree_lt (sub_ne_zero.2 hne')).2 hd
        exact hne' (sub_eq_zero.1 hz)
    _ ≤ (U.powersetCard t).card := by
        refine Finset.card_le_card fun A hA => ?_
        rw [Finset.mem_biUnion] at hA
        obtain ⟨h, _, hA⟩ := hA
        rw [Finset.mem_powersetCard] at hA ⊢
        exact ⟨hA.1.trans (hRU h), hA.2⟩
    _ = (m - 1).choose t := by rw [Finset.card_powersetCard, hUcard]

/-- The set of `h` with `deg h < t < deg gcd (f + h) g` is finite (of size `≤ binom (m-1, t)`). -/
theorem finite_bad_polynomials {g : K[X]} {m : ℕ} (hgsq : Squarefree g) (hgm : g.natDegree = m)
    (hsplit : g.roots.card = m) {α : K} (hα : g.IsRoot α) (f : K[X]) (t : ℕ) :
    {h : K[X] | h.degree < t ∧ t < (EuclideanDomain.gcd (f + h) g).natDegree}.Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hSc⟩ := Set.Infinite.exists_subset_card_eq hinf ((m - 1).choose t + 1)
  have h1 := sum_choose_gcd_le_choose hgsq hgm hsplit hα f t S (fun h hh => hSsub hh)
  have h2 : S.card ≤ ∑ h ∈ S, ((EuclideanDomain.gcd (f + h) g).natDegree - 1).choose t := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun h hh => ?_
    exact Nat.choose_pos (by have := (hSsub hh).2; omega)
  omega

end ChowlaAndTwinPrimeOverFqT
