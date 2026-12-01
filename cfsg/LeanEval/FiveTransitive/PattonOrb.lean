module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Torsor.Basic

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Classical

variable {K Ω : Type*} [AddCommGroup K] [AddAction K Ω]

theorem stabilizer_vadd_eq (k : K) (y : Ω) :
    AddAction.stabilizer K (k +ᵥ y) = AddAction.stabilizer K y := by
  ext a
  simp only [AddAction.mem_stabilizer_iff]
  constructor
  · intro h
    apply AddAction.injective k
    show k +ᵥ (a +ᵥ y) = k +ᵥ y
    rw [vadd_comm]; exact h
  · intro h
    rw [vadd_comm, h]

/-- The `K`-orbits with pairwise distinct stabilisers are disjoint, so their total size is at most
`|Ω|`. -/
theorem sum_index_le_card [Finite K] [Fintype Ω] [Nonempty Ω] (S : Finset (AddSubgroup K))
    (hS : ∀ B ∈ S, ∃ y : Ω, AddAction.stabilizer K y = B) :
    ∑ B ∈ S, B.index ≤ Fintype.card Ω := by
  choose! y hy using hS
  have hcard : ∀ B ∈ S, B.index = (AddAction.orbit K (y B)).toFinset.card := by
    intro B hB
    have h := AddAction.index_stabilizer K (y B)
    rw [hy B hB] at h
    rw [h]; exact Set.ncard_eq_toFinset_card' _
  have hdisj : (S : Set (AddSubgroup K)).PairwiseDisjoint
      (fun B => (AddAction.orbit K (y B)).toFinset) := by
    intro B hB B' hB' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    simp only [Set.mem_toFinset] at hz hz'
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨k', hk'⟩ := hz'
    apply hne
    calc B = AddAction.stabilizer K (y B) := (hy B hB).symm
      _ = AddAction.stabilizer K (k +ᵥ y B) := (stabilizer_vadd_eq k _).symm
      _ = AddAction.stabilizer K (k' +ᵥ y B') := by simp only at hk'; rw [hk']
      _ = AddAction.stabilizer K (y B') := stabilizer_vadd_eq k' _
      _ = B' := hy B' hB'
  calc ∑ B ∈ S, B.index = ∑ B ∈ S, (AddAction.orbit K (y B)).toFinset.card :=
        Finset.sum_congr rfl hcard
    _ = (S.biUnion fun B => (AddAction.orbit K (y B)).toFinset).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card Ω := Finset.card_le_univ _

end CFSG.Applications.LeanEval.FiveTransitive.Patton
