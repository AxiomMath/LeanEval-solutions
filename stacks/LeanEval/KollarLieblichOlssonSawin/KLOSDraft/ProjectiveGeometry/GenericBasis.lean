module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiIndep

set_option maxSynthPendingDepth 3

/-!
# Existence of generic bases

For a nonempty open set `L` of lines of `V` (`dim V ≥ 1`, `k` infinite), there is a basis `y`
of `V` such that for any two disjoint nonempty sets `S₁, S₂` of indices, the line through
`Σ_{S₁} y` and `Σ_{S₂} y` lies in `L`.
-/

@[expose] public noncomputable section

universe u v

open Module

namespace KLOS

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {L : Set (Submodule k V)}

/-- The linear map `y ↦ (Σ_{S₁} y, Σ_{S₂} y)`. -/
def sumPairMap {ι : Type*} [Fintype ι] (S1 S2 : Finset ι) : (ι → V) →ₗ[k] V × V :=
  LinearMap.prod (∑ i ∈ S1, LinearMap.proj i) (∑ i ∈ S2, LinearMap.proj i)

lemma sumPairMap_apply {ι : Type*} [Fintype ι] (S1 S2 : Finset ι) (y : ι → V) :
    sumPairMap (k := k) S1 S2 y = (∑ i ∈ S1, y i, ∑ i ∈ S2, y i) := by
  simp [sumPairMap]

theorem exists_generic_basis [Infinite k] (hn : 0 < finrank k V) (hLo : IsOpenLines L)
    (hne : ∃ u w, GoodPair L u w) :
    ∃ y : Fin (finrank k V) → V, LinearIndependent k y ∧
      ∀ S1 S2 : Finset (Fin (finrank k V)), Disjoint S1 S2 → S1.Nonempty → S2.Nonempty →
        GoodPair L (∑ i ∈ S1, y i) (∑ i ∈ S2, y i) := by
  classical
  obtain ⟨u, w, huw⟩ := hne
  let n := finrank k V
  let U : Option (Finset (Fin n) × Finset (Fin n)) → Set (Fin n → V) := fun o =>
    match o with
    | none => {y | LinearIndependent k y}
    | some (S1, S2) =>
      if Disjoint S1 S2 ∧ S1.Nonempty ∧ S2.Nonempty then
        {y | GoodPair L (∑ i ∈ S1, y i) (∑ i ∈ S2, y i)}
      else Set.univ
  obtain ⟨y, hy⟩ := exists_mem_iInter_of_isZariskiOpen (k := k) (Finset.univ) U (by
    intro o _
    rcases o with _ | ⟨S1, S2⟩
    · exact isZariskiOpen_linearIndependent hn
    · simp only [U]
      split_ifs
      · have := IsZariskiOpen.preimage_affine hLo (sumPairMap (k := k) S1 S2) 0
        convert this using 1
        ext y
        simp [sumPairMap_apply, goodPair_iff_mem]
      · exact isZariskiOpen_univ') (by
    intro o _
    rcases o with _ | ⟨S1, S2⟩
    · exact ⟨_, (finBasis k V).linearIndependent⟩
    · simp only [U]
      split_ifs with h
      · obtain ⟨hd, ⟨i1, hi1⟩, ⟨i2, hi2⟩⟩ := h
        have hne12 : i1 ≠ i2 := fun e => Finset.disjoint_left.1 hd hi1 (e ▸ hi2)
        refine ⟨Pi.single i1 u + Pi.single i2 w, ?_⟩
        simp only [Set.mem_setOf_eq, Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have e1 : ∑ i ∈ S1, (Pi.single i1 u : Fin n → V) i = u := by
          rw [Finset.sum_pi_single' i1 u S1]; simp [hi1]
        have e2 : ∑ i ∈ S1, (Pi.single i2 w : Fin n → V) i = 0 := by
          rw [Finset.sum_pi_single' i2 w S1]
          have : i2 ∉ S1 := fun h => Finset.disjoint_left.1 hd h hi2
          simp [this]
        have e3 : ∑ i ∈ S2, (Pi.single i1 u : Fin n → V) i = 0 := by
          rw [Finset.sum_pi_single' i1 u S2]
          have : i1 ∉ S2 := fun h => Finset.disjoint_left.1 hd hi1 h
          simp [this]
        have e4 : ∑ i ∈ S2, (Pi.single i2 w : Fin n → V) i = w := by
          rw [Finset.sum_pi_single' i2 w S2]; simp [hi2]
        rw [e1, e2, e3, e4]
        simpa using huw
      · exact ⟨0, trivial⟩)
  refine ⟨y, hy none (Finset.mem_univ _), fun S1 S2 hd h1 h2 => ?_⟩
  have := hy (some (S1, S2)) (Finset.mem_univ _)
  simpa [U, hd, h1, h2] using this

end KLOS

end
