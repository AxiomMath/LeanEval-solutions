module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# Transport of the topological predicates along homeomorphisms

`AmpleCrit` and `SimCrit` are defined from the topological space (and the specialization order via
`CodimOne`) alone, so they are preserved by a homeomorphism `φ : X ≃ₜ Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}}

private theorem symm_codimOneEquiv_aux (φ : X ≃ₜ Y) (x : CodimOne X) :
    codimOneEquiv φ.symm (codimOneEquiv φ x) = x :=
  Subtype.ext (by simp [codimOneEquiv_apply])

private theorem cl_single (φ : X ≃ₜ Y) (a : X) : closure {φ a} = φ '' closure {a} := by
  rw [φ.image_closure, Set.image_singleton]

private theorem isDivSet_image (φ : X ≃ₜ Y) {D : Set X} (h : IsDivSet X D) :
    IsDivSet Y (φ '' D) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨codimOneEquiv φ '' S, hS.image _, ?_⟩
  rw [Set.image_iUnion₂]
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨codimOneEquiv φ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [codimOneEquiv_apply, cl_single φ]; exact hy
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [codimOneEquiv_apply, cl_single φ] at hy; exact hy

private theorem ampleCrit_map (φ : X ≃ₜ Y) (x : CodimOne X) (h : AmpleCrit X x) :
    AmpleCrit Y (codimOneEquiv φ x) := by
  intro D' hD' p' q' hp hq hpq hpD hqD
  have hD : IsDivSet X (φ.symm '' D') := isDivSet_image φ.symm hD'
  obtain ⟨H, hH, hHD, hpH, hqH⟩ := h (φ.symm '' D') hD (φ.symm p') (φ.symm q')
    (by simpa using φ.symm.isClosedMap _ hp) (by simpa using φ.symm.isClosedMap _ hq)
    (by simpa using hpq)
    (by simpa using hpD) (by simpa using hqD)
  refine ⟨φ '' H, isDivSet_image φ hH, ?_, ?_, ?_⟩
  · have := congrArg (φ '' ·) hHD
    simp only [Set.image_inter φ.injective, ← Set.image_comp, Homeomorph.self_comp_symm,
      Set.image_id', id_eq] at this
    rw [codimOneEquiv_apply, cl_single φ, this]
  · intro hm
    obtain ⟨a, ha, he⟩ := hm
    have : a = φ.symm p' := by rw [← he]; simp
    exact hpH (this ▸ ha)
  · refine ⟨φ.symm q', hqH, by simp⟩

theorem ampleCrit_transport (φ : X ≃ₜ Y) (x : CodimOne X) :
    AmpleCrit X x ↔ AmpleCrit Y (codimOneEquiv φ x) := by
  refine ⟨ampleCrit_map φ x, fun h => ?_⟩
  simpa [symm_codimOneEquiv_aux] using ampleCrit_map φ.symm _ h

private theorem simCrit_map (φ : X ≃ₜ Y) (x₁ x₂ : CodimOne X) (h : SimCrit X x₁ x₂) :
    SimCrit Y (codimOneEquiv φ x₁) (codimOneEquiv φ x₂) := by
  intro Z₁ Z₂ hc₁ hc₂ hi₁ hi₂ hd hk₁ hk₂
  have dimeq : ∀ Z : Set Y, topologicalKrullDim (φ.symm '' Z) = topologicalKrullDim Z := fun Z =>
    (topologicalKrullDim_eq_of_homeomorph (φ.symm.image Z)).symm
  obtain ⟨y, hy, h1, h2⟩ := h (φ.symm '' Z₁) (φ.symm '' Z₂) (φ.symm.isClosedMap _ hc₁)
    (φ.symm.isClosedMap _ hc₂) (hi₁.image _ φ.symm.continuous.continuousOn)
    (hi₂.image _ φ.symm.continuous.continuousOn)
    (by simpa [Set.disjoint_image_iff φ.symm.injective] using hd)
    (by rw [dimeq]; exact hk₁) (by rw [dimeq]; exact hk₂)
  refine ⟨codimOneEquiv φ y, ampleCrit_map φ y hy, ?_, ?_⟩
  · have := congrArg (φ '' ·) h1
    simp only [Set.image_inter φ.injective, ← Set.image_comp, Homeomorph.self_comp_symm,
      Set.image_id', id_eq] at this
    rw [codimOneEquiv_apply, codimOneEquiv_apply, cl_single φ, cl_single φ]
    simpa [← Set.image_comp] using this
  · have := congrArg (φ '' ·) h2
    simp only [Set.image_inter φ.injective, ← Set.image_comp, Homeomorph.self_comp_symm,
      Set.image_id', id_eq] at this
    rw [codimOneEquiv_apply, codimOneEquiv_apply, cl_single φ, cl_single φ]
    simpa [← Set.image_comp] using this

theorem simCrit_transport (φ : X ≃ₜ Y) (x₁ x₂ : CodimOne X) :
    SimCrit X x₁ x₂ ↔ SimCrit Y (codimOneEquiv φ x₁) (codimOneEquiv φ x₂) := by
  refine ⟨simCrit_map φ x₁ x₂, fun h => ?_⟩
  simpa [symm_codimOneEquiv_aux] using simCrit_map φ.symm _ _ h

end KLOS

end
