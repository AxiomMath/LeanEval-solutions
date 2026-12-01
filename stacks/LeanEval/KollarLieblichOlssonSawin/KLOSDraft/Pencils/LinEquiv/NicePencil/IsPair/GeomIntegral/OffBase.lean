module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.OffBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
import StacksFrontier.Topology.Dimension.Euclidean

set_option maxSynthPendingDepth 3

/-!
# `Z ∖ {x₀}` is geometrically integral when `Z` is geometrically irreducible of dimension `≥ 1`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem geomIntegral_offBase_pt (x₀ : X) (hcl : IsClosed ({x₀} : Set X)) (D : X.IdealSheafData)
    (hGI : KLOS.Bertini.Tuple.GI f D)
    (hd : topologicalKrullDim (D.support : Set X) ≠ 0)
    (hred : GeometricallyReduced (Bertini.offBaseHom f D
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩))) :
    GeometricallyIntegral (Bertini.offBaseHom f D
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x₀}, isClosed_closure⟩)) := by
  set W := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure {x₀}, isClosed_closure⟩ : TopologicalSpace.Closeds X) with hW
  have hWs : (W.support : Set X) = closure {x₀} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hirr := hGI.isIrreducible
  haveI : Nonempty (Bertini.offBase D W) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    apply hd
    have hsub : (D.support : Set X) ⊆ {x₀} := by
      intro x hx
      rw [← Scheme.IdealSheafData.range_subschemeι] at hx
      obtain ⟨z, rfl⟩ := hx
      by_contra hxz
      apply hne.false
      refine ⟨z, ?_⟩
      show D.subschemeι z ∈ (W.support.compl : X.Opens)
      show D.subschemeι z ∉ (W.support : Set X)
      rw [hWs, hcl.closure_eq]; exact hxz
    obtain ⟨y, hy⟩ := hirr.nonempty
    have heq : (D.support : Set X) = {x₀} :=
      Set.Subset.antisymm hsub (by
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        have := hsub hy; rw [Set.mem_singleton_iff] at this; subst this; exact hy)
    rw [heq]
    haveI : Unique ({x₀} : Set X) := Set.uniqueSingleton x₀
    exact topologicalKrullDim_eq_zero_of_t2Space _
  haveI : GeometricallyIrreducible (D.subschemeι ≫ f) := hGI
  haveI : GeometricallyIrreducible (Bertini.offBaseHom f D W) :=
    KLOS.FreshPair.geometricallyIrreducible_comp_isOpenImmersion
      (D.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens)).ι (D.subschemeι ≫ f)
  haveI := hred
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.NicePencil.IsPairProof

end
