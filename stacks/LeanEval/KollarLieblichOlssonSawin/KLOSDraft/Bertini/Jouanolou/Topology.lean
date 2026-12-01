module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.NoetherianSpace

set_option maxSynthPendingDepth 3

/-!
# Topological lemma: irreducibility from a dense open piece (node N-top)

If `Z` is a closed subset of a noetherian space, `U` is open, `Z ∩ U` is irreducible and every
irreducible component of `Z` meets `U`, then `Z` is irreducible.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.Jouanolou

open TopologicalSpace

/-- Irreducibility of a closed set from irreducibility of a piece meeting every component. -/
theorem isIrreducible_of_inter_isOpen {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {Z U : Set α} (hZ : IsClosed Z) (hU : IsOpen U) (h : IsIrreducible (Z ∩ U))
    (hcomp : ∀ C : Set α, C ⊆ Z → IsClosed C → IsIrreducible C →
      (∀ C' : Set α, C ⊆ C' → C' ⊆ Z → IsIrreducible C' → C' = C) → (C ∩ U).Nonempty) :
    IsIrreducible Z := by
  have hW : IsIrreducible (closure (Z ∩ U)) := h.closure
  have hWZ : closure (Z ∩ U) ⊆ Z := closure_minimal Set.inter_subset_left hZ
  have hZW : Z ⊆ closure (Z ∩ U) := by
    intro z hz
    -- the irreducible component of `Z` through `z`
    have hz' : (⟨z, hz⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨C₀, hC₀, hzC₀⟩ := hz'
    set C : Set α := Subtype.val '' C₀ with hC
    have hC0irr : IsIrreducible C₀ := hC₀.1
    have hCirr : IsIrreducible C := hC0irr.image _ continuous_subtype_val.continuousOn
    have hCsub : C ⊆ Z := by
      rintro _ ⟨w, -, rfl⟩; exact w.2
    have hCclosed : IsClosed C := by
      have : IsClosed C₀ := isClosed_of_mem_irreducibleComponents C₀ hC₀
      exact hZ.isClosedMap_subtype_val _ this
    have hmax : ∀ C' : Set α, C ⊆ C' → C' ⊆ Z → IsIrreducible C' → C' = C := by
      intro C' hCC' hC'Z hC'irr
      set C'' : Set Z := Subtype.val ⁻¹' C' with hC''
      have himg : Subtype.val '' C'' = C' := by
        rw [hC'', Set.image_preimage_eq_inter_range, Subtype.range_coe]
        exact Set.inter_eq_left.mpr hC'Z
      have hC''pre : IsPreirreducible C'' := by
        intro u v hu hv ⟨p, hpC, hpu⟩ ⟨q, hqC, hqv⟩
        obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
        obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp hv
        obtain ⟨r, hrC, hru, hrv⟩ := hC'irr.2 u' v' hu' hv' ⟨p.1, hpC, hpu⟩ ⟨q.1, hqC, hqv⟩
        exact ⟨⟨r, hC'Z hrC⟩, hrC, hru, hrv⟩
      have hC''ne : C''.Nonempty := by
        exact ⟨⟨z, hz⟩, hCC' ⟨⟨z, hz⟩, hzC₀, rfl⟩⟩
      have hC0sub : C₀ ⊆ C'' := fun w hw => hCC' ⟨w, hw, rfl⟩
      have heq : C'' = C₀ := hC₀.2 ⟨hC''ne, hC''pre⟩ hC0sub |>.antisymm hC0sub
      rw [← himg, heq]
    obtain ⟨y, hyC, hyU⟩ := hcomp C hCsub hCclosed hCirr hmax
    have hyZ : y ∈ Z ∩ U := ⟨hCsub hyC, hyU⟩
    have hCW : C ⊆ closure (Z ∩ U) := by
      have : C ⊆ closure (C ∩ U) := by
        intro x hx
        rw [mem_closure_iff]
        intro v hv hxv
        obtain ⟨r, hrC, hrU, hrv⟩ := hCirr.2 U v hU hv ⟨y, hyC, hyU⟩ ⟨x, hx, hxv⟩
        exact ⟨r, hrv, hrC, hrU⟩
      exact this.trans (closure_mono (Set.inter_subset_inter_left _ hCsub))
    exact hCW ⟨⟨z, hz⟩, hzC₀, rfl⟩
  exact (Set.Subset.antisymm hWZ hZW) ▸ hW

end KLOS.Bertini.Jouanolou

end
