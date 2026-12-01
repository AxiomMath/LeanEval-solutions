module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.TopAux

set_option maxSynthPendingDepth 3

/-!
# Transfer of irreducible components and dimensions along a homeomorphism
-/

@[expose] public noncomputable section

open Order TopologicalSpace

universe u v

namespace KLOS.Bertini

theorem homeo_image_mem_irreducibleComponents {X : Type u} {X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] (e : X ≃ₜ X') {C : Set X} (hC : C ∈ irreducibleComponents X) :
    e '' C ∈ irreducibleComponents X' :=
  image_mem_irreducibleComponents_of_isPreirreducible_fiber e e.continuous e.isOpenMap
    (fun x => by
      have : e ⁻¹' {x} = {e.symm x} := by ext y; exact (e.eq_symm_apply).symm
      rw [this]; exact isPreirreducible_singleton)
    e.surjective hC

theorem homeo_topologicalKrullDim_image {X : Type u} {X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] (e : X ≃ₜ X') (C : Set X) :
    topologicalKrullDim (e '' C) = topologicalKrullDim C :=
  (IsHomeomorph.topologicalKrullDim_eq _ (e.image C).isHomeomorph).symm

/-- Equidimensionality transfers along a homeomorphism. -/
theorem homeo_forall_irreducibleComponents_dim {X : Type u} {X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] (e : X ≃ₜ X') {m : WithBot ℕ∞}
    (h : ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = m) :
    ∀ C' ∈ irreducibleComponents X', topologicalKrullDim C' = m := fun C' hC' => by
  have h1 := h _ (homeo_image_mem_irreducibleComponents e.symm hC')
  rw [homeo_topologicalKrullDim_image] at h1
  exact h1

end KLOS.Bertini

end
