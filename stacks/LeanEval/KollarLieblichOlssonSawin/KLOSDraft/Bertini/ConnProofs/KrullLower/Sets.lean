module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.Topo

set_option maxSynthPendingDepth 3

/-!
# Irreducible components versus maximal irreducible subsets, for embeddings
-/

@[expose] public noncomputable section

open Order TopologicalSpace

universe u v

namespace KLOS.Bertini.Conn

section
variable {Y : Type u} [TopologicalSpace Y] {S : Set Y}

/-- Irreducible components of a subspace are maximal irreducible subsets of the subspace. -/
theorem comp_image_maximal {F : Set S} (hF : F ∈ irreducibleComponents S) :
    IsIrreducible (Subtype.val '' F) ∧ ∀ G : Set Y, IsIrreducible G → G ⊆ S →
      Subtype.val '' F ⊆ G → G ⊆ Subtype.val '' F := by
  refine ⟨hF.1.image _ continuous_subtype_val.continuousOn, fun G hG hGS hFG => ?_⟩
  haveI := Subtype.irreducibleSpace hG
  have h1 : IsIrreducible (Subtype.val ⁻¹' G : Set S) := by
    have := (IrreducibleSpace.isIrreducible_univ G).image (Set.inclusion hGS)
      (continuous_inclusion hGS).continuousOn
    convert this using 1
    ext x
    simp only [Set.mem_preimage, Set.image_univ, Set.mem_range]
    constructor
    · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha
  have h2 : F ⊆ Subtype.val ⁻¹' G := fun x hx => hFG ⟨x, hx, rfl⟩
  have h3 := hF.2 h1 h2
  intro y hy
  exact ⟨⟨y, hGS hy⟩, h3 hy, rfl⟩

/-- Maximal irreducible subsets of a subspace pull back to irreducible components. -/
theorem preimage_mem_irreducibleComponents {F : Set Y} (hF : IsIrreducible F) (hFS : F ⊆ S)
    (hmax : ∀ G : Set Y, IsIrreducible G → G ⊆ S → F ⊆ G → G ⊆ F) :
    (Subtype.val ⁻¹' F : Set S) ∈ irreducibleComponents S := by
  haveI := Subtype.irreducibleSpace hF
  have h1 : IsIrreducible (Subtype.val ⁻¹' F : Set S) := by
    have := (IrreducibleSpace.isIrreducible_univ F).image (Set.inclusion hFS)
      (continuous_inclusion hFS).continuousOn
    convert this using 1
    ext x
    simp only [Set.mem_preimage, Set.image_univ, Set.mem_range]
    constructor
    · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha
  refine ⟨h1, fun G hG hle => ?_⟩
  have h2 : IsIrreducible (Subtype.val '' G) := hG.image _ continuous_subtype_val.continuousOn
  have h3 : F ⊆ Subtype.val '' G := fun y hy => ⟨⟨y, hFS hy⟩, hle hy, rfl⟩
  have h4 := hmax _ h2 (by rintro _ ⟨a, -, rfl⟩; exact a.2) h3
  intro a ha
  exact h4 ⟨a, ha, rfl⟩

end

section
variable {A : Type v} {Y : Type u} [TopologicalSpace A] [TopologicalSpace Y]

/-- Components of the source of an embedding give maximal irreducible subsets of the range, of
the same dimension. -/
theorem comp_embedding_maximal {Q : A → Y} (hQ : Topology.IsEmbedding Q) {C : Set A}
    (hC : C ∈ irreducibleComponents A) :
    IsIrreducible (Q '' C) ∧ Q '' C ⊆ Set.range Q ∧
      (∀ G : Set Y, IsIrreducible G → G ⊆ Set.range Q → Q '' C ⊆ G → G ⊆ Q '' C) ∧
      topologicalKrullDim (Q '' C) = topologicalKrullDim C := by
  let e : A ≃ₜ Set.range Q := hQ.toHomeomorph
  have h1 := image_mem_irreducibleComponents_homeo e hC
  obtain ⟨h2, h3⟩ := comp_image_maximal h1
  have himg : Subtype.val '' (e '' C) = Q '' C := by
    ext y; simp [e, Topology.IsEmbedding.toHomeomorph]
  rw [himg] at h2 h3
  refine ⟨h2, Set.image_subset_range _ _, h3, ?_⟩
  have hd1 : topologicalKrullDim (e '' C) = topologicalKrullDim C :=
    (e.image C).isHomeomorph.topologicalKrullDim_eq.symm
  rw [← hd1]
  have hd2 : topologicalKrullDim (Subtype.val '' (e '' C)) = topologicalKrullDim (e '' C) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (e '' C)).isHomeomorph.topologicalKrullDim_eq.symm
  rw [← hd2, himg]

/-- Conversely, a maximal irreducible subset of the range of an embedding is the image of an
irreducible component of the source, of the same dimension. -/
theorem exists_comp_of_embedding_maximal {Q : A → Y} (hQ : Topology.IsEmbedding Q) {F : Set Y}
    (hF : IsIrreducible F) (hFS : F ⊆ Set.range Q)
    (hmax : ∀ G : Set Y, IsIrreducible G → G ⊆ Set.range Q → F ⊆ G → G ⊆ F) :
    ∃ C ∈ irreducibleComponents A, topologicalKrullDim C = topologicalKrullDim F := by
  let e : A ≃ₜ Set.range Q := hQ.toHomeomorph
  have h1 := preimage_mem_irreducibleComponents hF hFS hmax
  have h2 := image_mem_irreducibleComponents_homeo e.symm h1
  refine ⟨_, h2, ?_⟩
  have hd1 : topologicalKrullDim (e.symm '' (Subtype.val ⁻¹' F : Set (Set.range Q))) =
      topologicalKrullDim (Subtype.val ⁻¹' F : Set (Set.range Q)) :=
    ((e.symm).image _).isHomeomorph.topologicalKrullDim_eq.symm
  rw [hd1]
  have himg : Subtype.val '' (Subtype.val ⁻¹' F : Set (Set.range Q)) = F := by
    ext y; constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hy; exact ⟨⟨y, hFS hy⟩, hy, rfl⟩
  have hd2 := (Topology.IsEmbedding.subtypeVal.homeomorphImage
    (Subtype.val ⁻¹' F : Set (Set.range Q))).isHomeomorph.topologicalKrullDim_eq
  rw [himg] at hd2
  exact hd2

end

end KLOS.Bertini.Conn
