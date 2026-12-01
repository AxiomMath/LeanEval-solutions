module

public import TauCeti.Combinatorics.Young.StandardTableau.Corner
public import TauCeti.Combinatorics.Young.Partitions
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.YoungCount
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.YoungBound
public import Mathlib.Basic.Real.Basic

/-!
# Lower bound and counting for `f^λ`

`f^λ = standardCount λ` is the number of standard Young tableaux.  Writing `m(λ) = n - max(λ₁, λ'₁)`
we show `f^λ ≥ 2^⌊m(λ)/2⌋` by induction using the branching rule `f^λ = Σ_{corners c} f^{λ - c}`,
and that at most `2^k` diagrams of size `n` have `λ₁ = n - k`.  See `YoungSum.lean` for the resulting bound on the zeta sum.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: Liebeck–Shalev, J. Algebra 276 (2004) §2 (lower bounds for `f^λ`); branching rule: James–Kerber 2.4.3.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open TauCeti

/-- Exponential lower bound `f^λ ≥ 2^⌊(n - max(λ₁, λ'₁))/2⌋`. -/
theorem two_pow_le_standardCount (μ : YoungDiagram) :
    2 ^ ((μ.card - max (μ.rowLen 0) (μ.colLen 0)) / 2) ≤ standardCount μ :=
  two_pow_le_standardCount_aux _ μ rfl

/-- At most `p(k)` Young diagrams with `n` cells have first row of length `n - k`. -/
theorem card_filter_rowLen_zero_le_card_partition (n k : ℕ) :
    ((Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).rowLen 0 + k = n)).card ≤ Fintype.card k.Partition := by
  classical
  set S : Finset (Multiset ℕ) := (Finset.univ : Finset k.Partition).image (·.parts) with hS
  have hmem : ∀ μ ∈ (Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).rowLen 0 + k = n), μ.parts = 0 ∨ (n - k) ∈ μ.parts := by
    intro μ hμ
    have h := (Finset.mem_filter.mp hμ).2
    rcases parts_eq_zero_or_mem_of_rowLen μ with h0 | h1
    · exact Or.inl h0
    · right; have : (YoungDiagram.ofPartition μ).rowLen 0 = n - k := by omega
      rwa [this] at h1
  calc _ ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun μ => μ.parts.erase (n - k)) ?_ ?_
        · intro μ hμ
          have hμ' : μ ∈ (Finset.univ : Finset n.Partition).filter
              (fun μ => (YoungDiagram.ofPartition μ).rowLen 0 + k = n) := hμ
          simp only [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          rcases hmem μ hμ' with h0 | h1
          · refine ⟨⟨0, by simp, ?_⟩, ?_⟩
            · have h := (Finset.mem_filter.mp hμ').2
              have := μ.parts_sum
              rw [h0] at this
              rw [Multiset.sum_zero] at this ⊢; omega
            · simp [h0]
          · refine ⟨⟨μ.parts.erase (n - k), fun hi => μ.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩, rfl⟩
            have := Multiset.sum_erase h1
            have h2 := μ.parts_sum
            have h := (Finset.mem_filter.mp hμ').2
            omega
        · intro μ hμ ν hν h
          have hμ' := hmem μ hμ
          have hν' := hmem ν hν
          apply Nat.Partition.ext
          simp only at h
          rcases hμ' with h0 | h1 <;> rcases hν' with g0 | g1
          · rw [h0, g0]
          · exfalso
            have := μ.parts_sum; rw [h0] at this
            have hp := ν.parts_pos g1
            simp at this; omega
          · exfalso
            have := ν.parts_sum; rw [g0] at this
            have hp := μ.parts_pos h1
            simp at this; omega
          · rw [← Multiset.cons_erase h1, ← Multiset.cons_erase g1, h]
    _ ≤ Fintype.card k.Partition := by
        rw [hS]; exact Finset.card_image_le.trans (by simp)

/-- At most `2^k` Young diagrams with `n` cells have first row of length `n - k`. -/
theorem card_filter_rowLen_zero_le (n k : ℕ) :
    ((Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).rowLen 0 + k = n)).card ≤ 2 ^ k :=
  (card_filter_rowLen_zero_le_card_partition n k).trans (card_partition_le k)

end NikolovSegal.KeyThm.T1
