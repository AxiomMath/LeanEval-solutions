module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `BertiniBase/Reduced.lean`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace


universe u

namespace KLOS.P648.Hodge

/-- A reduced open `U ⊆ Y` containing the generic point `y` of `Y`: the stalk of `Y` at `y` is a
field. -/
theorem isField_stalk_of_isGenericPoint_of_open_reduced (Y : Scheme.{u}) (U : Y.Opens)
    [IsReduced (U : Scheme)] (y : Y) (hy : IsGenericPoint y Set.univ) (hyU : y ∈ U) :
    IsField (Y.presheaf.stalk y) := by
  let x : (U : Scheme) := ⟨y, hyU⟩
  have hcl : _root_.closure {x} = Set.univ := by
    rw [U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    have : _root_.closure {y} = Set.univ := hy
    show U.ι ⁻¹' _root_.closure {U.ι x} = _
    have h2 : U.ι x = y := rfl
    rw [h2, this]; rfl
  have hirr : IsIrreducible (Set.univ : Set (U : Scheme)) := by
    rw [← hcl]; exact isIrreducible_singleton.closure
  have hmem : _root_.closure {x} ∈ irreducibleComponents (U : Scheme) := by
    rw [hcl]
    exact ⟨hirr, fun s _ _ => Set.subset_univ s⟩
  have hF := isField_stalk_of_closure_mem_irreducibleComponents (U : Scheme) x hmem
  haveI : IsIso (U.ι.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι x
  exact (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv.isField hF

end KLOS.P648.Hodge

end
