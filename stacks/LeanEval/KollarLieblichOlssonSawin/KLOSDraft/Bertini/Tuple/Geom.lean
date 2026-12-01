module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension

set_option maxSynthPendingDepth 3

/-!
# Geometric irreducibility of closed subschemes (helper for `Bertini/Tuple`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow

universe u

namespace KLOS.Bertini.Tuple

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The closed subscheme `D ⊆ X` is geometrically irreducible over `k`. -/
abbrev GI (D : X.IdealSheafData) : Prop := GeometricallyIrreducible (D.subschemeι ≫ f)

variable {f}

theorem GI.isIrreducible {D : X.IdealSheafData} (h : GI f D) :
    IsIrreducible (D.support : Set X) := by
  haveI : GeometricallyIrreducible (D.subschemeι ≫ f) := h
  haveI : IrreducibleSpace D.subscheme :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (D.subschemeι ≫ f)
  rw [← Scheme.IdealSheafData.range_subschemeι]
  have := (IrreducibleSpace.isIrreducible_univ D.subscheme).image _
    D.subschemeι.continuous.continuousOn
  simpa [Set.image_univ] using this

theorem GI.bot [GeometricallyIrreducible f] : GI f (⊥ : X.IdealSheafData) := by
  show GeometricallyIrreducible ((⊥ : X.IdealSheafData).subschemeι ≫ f)
  infer_instance

theorem topologicalKrullDim_support_subscheme (D : X.IdealSheafData) :
    topologicalKrullDim D.subscheme = topologicalKrullDim (D.support : Set X) := by
  have e := D.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  rw [← Scheme.IdealSheafData.range_subschemeι]

end KLOS.Bertini.Tuple

end
