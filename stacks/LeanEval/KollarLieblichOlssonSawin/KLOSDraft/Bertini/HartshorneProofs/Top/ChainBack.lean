module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim

set_option maxSynthPendingDepth 3

/-!
# Hartshorne's chain characterisation, direction (⇐)
-/

@[expose] public noncomputable section

open Order TopologicalSpace

namespace KLOS.Bertini

theorem isPreconnected_comp_inter_open {X : Type*} [TopologicalSpace X] {C W : Set X}
    (hC : C ∈ irreducibleComponents X) (hW : IsOpen W) : IsPreconnected (C ∩ W) := by
  have h : IsPreirreducible (C ∩ W) := by
    intro u v hu hv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
    obtain ⟨z, hz, hzu, hzv⟩ := hC.1.2 (u ∩ W) (v ∩ W) (hu.inter hW) (hv.inter hW)
      ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
    exact ⟨z, ⟨hz, hzu.2⟩, hzu.1, hzv.1⟩
  exact h.isPreconnected

theorem connectedSpace_compl_of_chain {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (c : ℕ)
    (hdim : (c : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (hch : ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
      Relation.ReflTransGen
        (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
          (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) C₁ C₂)
    (T : Set X) (hT : IsClosed T) (hTd : topologicalKrullDim T < (c : WithBot ℕ∞)) :
    ConnectedSpace ((Tᶜ : Set X)) := by
  have hTne : (Tᶜ).Nonempty := by
    by_contra h
    have : T = Set.univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      exact h
    subst this
    rw [topologicalKrullDim_univ] at hTd
    exact absurd hdim (not_le.mpr hTd)
  rw [← isConnected_iff_connectedSpace]
  refine ⟨hTne, ?_⟩
  intro u v hu hv hsub ⟨x, hxT, hxu⟩ ⟨y, hyT, hyv⟩
  by_contra hcon
  have hcon' : ∀ z, z ∉ T → z ∈ u → z ∈ v → False := fun z hz hzu hzv =>
    hcon ⟨z, hz, hzu, hzv⟩
  have hdich : ∀ B ∈ irreducibleComponents X, ¬ B ⊆ T →
      (∀ z ∈ B, z ∉ T → z ∈ u) ∨ (∀ z ∈ B, z ∉ T → z ∈ v) := by
    intro B hB hBT
    have hpc := isPreconnected_comp_inter_open hB hT.isOpen_compl
    obtain ⟨z0, hz0B, hz0T⟩ := Set.not_subset.mp hBT
    have hs : B ∩ Tᶜ ⊆ u ∪ v := fun z hz => hsub hz.2
    by_cases h1 : (B ∩ Tᶜ ∩ u).Nonempty
    · by_cases h2 : (B ∩ Tᶜ ∩ v).Nonempty
      · obtain ⟨w, hw, hwu, hwv⟩ := hpc u v hu hv hs h1 h2
        exact (hcon' w hw.2 hwu hwv).elim
      · left
        intro z hz hzT
        rcases hs ⟨hz, hzT⟩ with h | h
        · exact h
        · exact (h2 ⟨z, ⟨hz, hzT⟩, h⟩).elim
    · right
      intro z hz hzT
      rcases hs ⟨hz, hzT⟩ with h | h
      · exact (h1 ⟨z, ⟨hz, hzT⟩, h⟩).elim
      · exact h
  have hcover : ∀ z : X, ∃ C ∈ irreducibleComponents X, z ∈ C := by
    intro z
    obtain ⟨C, hC, hzC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z}
      isIrreducible_singleton
    exact ⟨C, hC, hzC rfl⟩
  obtain ⟨C, hC, hxC⟩ := hcover x
  obtain ⟨D, hD, hyD⟩ := hcover y
  have hCu : ∀ z ∈ C, z ∉ T → z ∈ u := by
    rcases hdich C hC (fun h => hxT (h hxC)) with h | h
    · exact h
    · exact fun z hz hzT => (hcon' x hxT hxu (h x hxC hxT)).elim
  have hDv : ∀ z ∈ D, z ∉ T → z ∈ v := by
    rcases hdich D hD (fun h => hyT (h hyD)) with h | h
    · exact fun z hz hzT => (hcon' y hyT (h y hyD hyT) hyv).elim
    · exact h
  have key : ∀ B, Relation.ReflTransGen
      (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) C B →
      B ∈ irreducibleComponents X ∧ ¬ B ⊆ T ∧ ∀ z ∈ B, z ∉ T → z ∈ u := by
    intro B hB
    induction hB with
    | refl => exact ⟨hC, fun h => hxT (h hxC), hCu⟩
    | @tail A B' _ hbc ih =>
      obtain ⟨hA, hnT, huA⟩ := ih
      obtain ⟨_, hB', hd⟩ := hbc
      have hABT : ¬ (A ∩ B' ⊆ T) := fun h =>
        absurd (hd.trans (topologicalKrullDim_mono h)) (not_le.mpr hTd)
      obtain ⟨z, hz, hzT⟩ := Set.not_subset.mp hABT
      refine ⟨hB', fun h => hzT (h hz.2), ?_⟩
      rcases hdich B' hB' (fun h => hzT (h hz.2)) with h | h
      · exact h
      · exact (hcon' z hzT (huA z hz.1 hzT) (h z hz.2 hzT)).elim
  obtain ⟨_, _, hDu⟩ := key D (hch C hC D hD)
  exact hcon' y hyT (hDu y hyD hyT) hyv

end KLOS.Bertini

end
