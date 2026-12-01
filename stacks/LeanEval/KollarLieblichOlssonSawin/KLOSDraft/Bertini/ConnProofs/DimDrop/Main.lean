module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.DimDrop.Transfer

set_option maxSynthPendingDepth 3

/-!
# Cutting by a section of an ample sheaf drops the dimension by at most one
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Opposite Topology

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

include g

theorem dim_le_dim_cut_add_one_aux (Z : Y.IdealSheafData) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤))
    (hne : Nonempty (Z ⊔ zeroSchemeOfSection Y L s).subscheme) :
    topologicalKrullDim Z.subscheme ≤
      topologicalKrullDim (Z ⊔ zeroSchemeOfSection Y L s).subscheme + 1 := by
  rw [Stacks.Chow.topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup₂_le fun C hC => ?_
  by_cases h0 : topologicalKrullDim C ≤ 0
  · refine h0.trans ?_
    have : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (Z ⊔ zeroSchemeOfSection Y L s).subscheme := by
      have : Nonempty (TopologicalSpace.IrreducibleCloseds (Z ⊔ zeroSchemeOfSection Y L s).subscheme) :=
        ⟨⟨closure {hne.some}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      exact Order.krullDim_nonneg
    exact this.trans (le_add_of_nonneg_right zero_le_one)
  · -- generic point of the component
    have hirr : IsIrreducible C := hC.1
    have hclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    set c := hirr.genericPoint with hc
    have hcl : closure ({c} : Set Z.subscheme) = C := by
      rw [hirr.isGenericPoint_genericPoint_closure.def]
      exact hclosed.closure_eq
    set x : Y := Z.subschemeι.base c with hx
    have hemb : IsClosedEmbedding Z.subschemeι.base := IsClosedImmersion.isClosedEmbedding _
    have hclx : closure ({x} : Set Y) = Z.subschemeι.base '' C := by
      rw [← hcl, hx, ← Set.image_singleton, hemb.closure_image_eq]
    have hxZ : closure ({x} : Set Y) ⊆ (Z.support : Set Y) := by
      rw [hclx, ← Scheme.IdealSheafData.range_subschemeι]
      exact Set.image_subset_range _ _
    haveI := isIntegral_integralComponentAt x
    have hrange : Set.range ((integralComponentAt x).subschemeι.base) =
        Z.subschemeι.base '' C := by
      rw [Scheme.IdealSheafData.range_subschemeι, coe_support_integralComponentAt, hclx]
    have hCX : topologicalKrullDim C ≤ topologicalKrullDim (integralComponentAt x).subscheme := by
      refine dim_le_of_isEmbedding_of_range_subset
        (a := fun p : C => Z.subschemeι.base p.1)
        (b := (integralComponentAt x).subschemeι.base) ?_
        (IsClosedImmersion.isClosedEmbedding _).isEmbedding ?_
      · exact hemb.isEmbedding.comp IsEmbedding.subtypeVal
      · rw [hrange]; rintro _ ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    exact hCX.trans (dim_integralComponent_le g Z L hL s x hxZ (fun h => h0 (hCX.trans h)))

end KLOS.Bertini.Conn
