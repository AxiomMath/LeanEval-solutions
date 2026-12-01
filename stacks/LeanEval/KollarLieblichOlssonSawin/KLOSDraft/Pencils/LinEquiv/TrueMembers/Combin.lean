module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Int.Star

set_option maxSynthPendingDepth 3

/-!
# A finite combinatorial lemma: equality in `deg S ≤ deg C ≤ deg Z`
-/

@[expose] public noncomputable section

namespace KLOS.TrueMembers

theorem eq_of_sum_le {ι : Type*} (w Z : ι → ℤ) (S C : Set ι) (hw : ∀ i, 0 < w i) (hSC : S ⊆ C)
    (hZ1 : ∀ i ∈ C, 1 ≤ Z i) (hZ0 : ∀ i ∉ C, Z i = 0) (hCfin : C.Finite) (e : ℤ)
    (hsum : ∑ᶠ i, Z i * w i = e) (hS : ∑ᶠ i ∈ S, w i = e) :
    S = C ∧ ∀ i ∈ C, Z i = 1 := by
  classical
  have hSfin : S.Finite := hCfin.subset hSC
  have h1 : ∑ᶠ i, Z i * w i = ∑ i ∈ hCfin.toFinset, Z i * w i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Function.mem_support] at hi
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hc
    exact hi (by rw [hZ0 i hc, zero_mul])
  have h2 : ∑ᶠ i ∈ S, w i = ∑ i ∈ hSfin.toFinset, w i := finsum_mem_eq_finite_toFinset_sum _ hSfin
  set c := hCfin.toFinset with hc
  set s := hSfin.toFinset with hs
  have hsc : s ⊆ c := fun i hi => by
    simp only [hs, hc, Set.Finite.mem_toFinset] at hi ⊢; exact hSC hi
  have hdiff := Finset.sum_sdiff hsc (f := w)
  have hnn1 : ∀ i ∈ c, 0 ≤ Z i * w i - w i := fun i hi => by
    have : i ∈ C := by simpa [hc] using hi
    have := hZ1 i this
    nlinarith [hw i]
  have hnn2 : ∀ i ∈ c \ s, 0 ≤ w i := fun i _ => (hw i).le
  have hsplit : ∑ i ∈ c, (Z i * w i - w i) + ∑ i ∈ c \ s, w i = 0 := by
    rw [Finset.sum_sub_distrib]
    have : ∑ i ∈ c, Z i * w i = e := by rw [← h1, hsum]
    have h3 : ∑ i ∈ s, w i = e := by rw [← h2, hS]
    linarith
  have a1 := Finset.sum_nonneg hnn1
  have a2 := Finset.sum_nonneg hnn2
  have e1 : ∑ i ∈ c, (Z i * w i - w i) = 0 := by linarith
  have e2 : ∑ i ∈ c \ s, w i = 0 := by linarith
  refine ⟨?_, fun i hi => ?_⟩
  · refine Set.Subset.antisymm hSC fun i hi => ?_
    by_contra hns
    have hmem : i ∈ c \ s := by
      simp only [Finset.mem_sdiff, hc, hs, Set.Finite.mem_toFinset]
      exact ⟨hi, hns⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn2).1 e2 i hmem
    exact (hw i).ne' this
  · have hmem : i ∈ c := by simpa [hc] using hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn1).1 e1 i hmem
    have hz : (Z i - 1) * w i = 0 := by linarith
    rcases mul_eq_zero.1 hz with h | h
    · linarith
    · exact absurd h (hw i).ne'

end KLOS.TrueMembers

end
