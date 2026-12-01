module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3d
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3b

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, P3z: extraction of the cocycle (P3b) and the assembled `exists_stage_pic`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

section Spread

variable {k₁ : Type u} [Field k₁]

/-- **P (generic Pic spreading)**, assembled from P2 (cover), P3b (cocycle of `𝓛`), P3c (spread),
P3d (glue + naturality). -/
theorem exists_stage_pic (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (𝓛 : (bc X₀ f₀ K).picardGroup) :
    ∃ (k₂ : IntermediateField k₁ K) (_ : k₂.FG) (𝓛₀ : (bc X₀ f₀ k₂).picardGroup),
      pullbackPicardHom (bcTower X₀ f₀ k₂ K) 𝓛₀ = 𝓛 := by
  obtain ⟨k₂, hk₂, ι, hι, V, haff, hV, hvan⟩ := exists_stage_trivialising_cover X₀ f₀ K 𝓛
  haveI := hι
  have hW : (⨆ i, bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hV]; exact Scheme.Hom.preimage_top _
  obtain ⟨cK, hcK⟩ := exists_cocycle_of_vanishing hW 𝓛 hvan
  obtain ⟨k₃, hk, hk₃, c₀, hWeq, hc₀⟩ := exists_spread_cocycle X₀ f₀ K k₂ hk₂ V haff cK
  have hV₃ : (⨆ i, bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ V i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hV]; exact Scheme.Hom.preimage_top _
  refine ⟨k₃, hk₃, c₀.cls hV₃, ?_⟩
  rw [c₀.cls_pullbackTo hV₃ (bcTower X₀ f₀ k₃ K) _ hWeq, hc₀, hcK]
  exact hW
  
end Spread

end KLOS.Descent.Glue

end
