module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Generic fibre of the graph closure: the topological assembly step

`connectedSpace_of_isClosedMap_surj_iso_off_finite` is the abstract topological heart of
`KLOS.Ji.GC.geometricallyConnected_genericFibre_of_good`: a closed surjection `π : F → Z` onto a
connected Noetherian sober space, which is a homeomorphism over the complement of a finite set `B`
of closed points (with `π⁻¹ B` nowhere dense), and such that `Z` has a single branch at each
`β ∈ B` (any two generizations of `β` have a common generization), has connected source.
-/

@[expose] public noncomputable section

open Topology

namespace KLOS.Ji.GC

/-- In a Noetherian sober space, a point of the closure of an open set specializes from a point of it. -/
theorem exists_specializes_of_mem_closure_isOpen {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.NoetherianSpace Z] [QuasiSober Z] {W : Set Z} (hW : IsOpen W) {z : Z}
    (hz : z ∈ closure W) : ∃ w ∈ W, w ⤳ z := by
  haveI : QuasiSober W := hW.isOpenEmbedding_subtypeVal.quasiSober
  haveI : TopologicalSpace.NoetherianSpace W := inferInstance
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := W)
  have hcov : (Subtype.val : W → Z) '' Set.univ ⊆
      ⋃ C ∈ irreducibleComponents W, closure ((Subtype.val : W → Z) '' C) := by
    rintro _ ⟨x, -, rfl⟩
    have : x ∈ ⋃₀ irreducibleComponents W := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨C, hC, hxC⟩ := this
    exact Set.mem_biUnion hC (subset_closure ⟨x, hxC, rfl⟩)
  have hz' : z ∈ ⋃ C ∈ irreducibleComponents W, closure ((Subtype.val : W → Z) '' C) := by
    have h1 : closure W ⊆ closure (⋃ C ∈ irreducibleComponents W,
        closure ((Subtype.val : W → Z) '' C)) := by
      refine closure_mono ?_
      simpa using hcov
    refine (?_ : closure (⋃ C ∈ irreducibleComponents W,
        closure ((Subtype.val : W → Z) '' C)) ⊆ _) (h1 hz)
    rw [hfin.closure_biUnion]
    simp only [closure_closure]
    exact subset_rfl
  obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz'
  have hirr : IsIrreducible C := hC.1
  have hclC : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  obtain ⟨g, hg⟩ := QuasiSober.sober hirr hclC
  refine ⟨g.1, g.2, ?_⟩
  rw [specializes_iff_mem_closure]
  have h2 : closure ((Subtype.val : W → Z) '' C) ⊆ closure {g.1} := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, hx, rfl⟩
    rw [← hg.def] at hx
    have := image_closure_subset_closure_image (f := (Subtype.val : W → Z)) continuous_subtype_val
      ⟨x, hx, rfl⟩
    simpa using this
  exact h2 hzC

theorem connectedSpace_of_isClosedMap_surj_iso_off_finite {F Z : Type*} [TopologicalSpace F]
    [TopologicalSpace Z] [TopologicalSpace.NoetherianSpace Z] [QuasiSober Z] [ConnectedSpace Z]
    (π : F → Z) (hπ : Continuous π) (hcl : IsClosedMap π) (hsurj : Function.Surjective π)
    (B : Set Z)
    (hdense : Dense (π ⁻¹' Bᶜ)) (hinj : Set.InjOn π (π ⁻¹' Bᶜ))
    (hopen : ∀ U : Set F, IsOpen U → U ⊆ π ⁻¹' Bᶜ → IsOpen (π '' U))
    (hBo : IsOpen Bᶜ)
    (hbranch : ∀ β ∈ B, ∀ w₁ w₂, w₁ ⤳ β → w₂ ⤳ β → ∃ ξ, ξ ⤳ w₁ ∧ ξ ⤳ w₂) :
    ConnectedSpace F := by
  haveI : Nonempty F := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z)
    obtain ⟨x, _⟩ := hsurj z
    exact ⟨x⟩
  haveI : PreconnectedSpace F := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_contra hne
    have hne1 : s ≠ ∅ := fun h => hne (Or.inl h)
    have hne2 : s ≠ Set.univ := fun h => hne (Or.inr h)
    set D : Set F := π ⁻¹' Bᶜ with hD
    have hDo : IsOpen D := hBo.preimage hπ
    have hAne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hne1
    have hA'ne : sᶜ.Nonempty := by
      rw [Set.nonempty_compl]; exact hne2
    have hs' : IsClopen sᶜ := hs.compl
    have hc1 : IsClosed (π '' s) := hcl _ hs.isClosed
    have hc2 : IsClosed (π '' sᶜ) := hcl _ hs'.isClosed
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_univ (α := Z)) _ _ hc1 hc2 (by
        intro y _
        obtain ⟨x, rfl⟩ := hsurj y
        by_cases hx : x ∈ s
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩) (by simpa using hAne.image π) (by simpa using hA'ne.image π)
    obtain ⟨x, hxs, rfl⟩ := hz1
    obtain ⟨x', hxs', hxx'⟩ := hz2
    have hzB : π x ∈ B := by
      by_contra hzB
      have h1 : x ∈ D := hzB
      have h2 : x' ∈ D := by
        show π x' ∈ Bᶜ
        rw [hxx']; exact hzB
      exact hxs' ((hinj h2 h1 hxx').symm ▸ hxs)
    set W := π '' (s ∩ D) with hW
    set W' := π '' (sᶜ ∩ D) with hW'
    have hWo : IsOpen W := hopen _ (hs.isOpen.inter hDo) Set.inter_subset_right
    have hW'o : IsOpen W' := hopen _ (hs'.isOpen.inter hDo) Set.inter_subset_right
    have hz : π x ∈ closure W := by
      have h1 : s ⊆ closure (s ∩ D) := hdense.open_subset_closure_inter hs.isOpen
      exact image_closure_subset_closure_image hπ ⟨x, h1 hxs, rfl⟩
    have hz' : π x ∈ closure W' := by
      have h1 : sᶜ ⊆ closure (sᶜ ∩ D) := hdense.open_subset_closure_inter hs'.isOpen
      refine image_closure_subset_closure_image hπ ⟨x', h1 hxs', hxx'⟩
    obtain ⟨w, hw, hwz⟩ := exists_specializes_of_mem_closure_isOpen hWo hz
    obtain ⟨w', hw', hwz'⟩ := exists_specializes_of_mem_closure_isOpen hW'o hz'
    obtain ⟨ξ, hξ1, hξ2⟩ := hbranch _ hzB w w' hwz hwz'
    have h1 : ξ ∈ W := hξ1.mem_open hWo hw
    have h2 : ξ ∈ W' := hξ2.mem_open hW'o hw'
    obtain ⟨y, ⟨hy1, hyD⟩, rfl⟩ := h1
    obtain ⟨y', ⟨hy1', hyD'⟩, hyy⟩ := h2
    exact hy1' (hinj hyD' hyD hyy ▸ hy1)
  exact { toPreconnectedSpace := ‹PreconnectedSpace F›, toNonempty := ‹Nonempty F› }

end KLOS.Ji.GC

end
