module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint

set_option maxSynthPendingDepth 3

/-!
# Dimension theory for the component model (book 10.1.15)

* `dim_closure_add_coheight`: for `Z` integral of finite type over a field, `dim closure{z} +
  codim z = dim Z`.
* `dim_closure_le_of_isIntegralHom`: an integral morphism does not increase the dimension of a
  closed point-closure.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.LeanEvalDefs

universe u

namespace KLOS.Bertini.CM

/-- **Dimension formula.** For an integral scheme of finite type over a field, the dimension of the
closure of a point plus its codimension is the dimension of the scheme. (The case `coheight z = 1`
is `KLOS.dim_closure_codimOne_aux`.) -/
theorem dim_closure_add_coheight {Z : Scheme.{u}} [IsIntegral Z] {F : Type u} [Field F]
    (g : Z ⟶ Spec (.of F)) [LocallyOfFiniteType g] (z : Z) :
    topologicalKrullDim (closure {z} : Set Z) + ((Order.coheight z : ℕ∞) : WithBot ℕ∞) =
      topologicalKrullDim Z := by
  have hform := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk F Z g z
  have hat := topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional F Z g
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace Z) z
  have hcl := topologicalKrullDim_closure_singleton_eq_trdeg F Z g z
  have hst : ringKrullDim (Z.presheaf.stalk z) = ((Order.coheight z : ℕ∞) : WithBot ℕ∞) :=
    ringKrullDim_stalk_eq_coheight z
  rw [hcl, ← hat, hform, hst]

/-- An integral morphism does not increase the dimension of the closure of a point. -/
theorem dim_closure_le_of_isIntegralHom {Y Z : Scheme.{u}} (h : Y ⟶ Z) [IsIntegralHom h] (y : Y) :
    topologicalKrullDim (closure {y} : Set Y) ≤ topologicalKrullDim (closure {h y} : Set Z) := by
  have hm : Set.MapsTo h.base (closure {y}) (closure {h y}) := by
    intro x hx
    have := (specializes_iff_mem_closure.2 hx).map h.continuous
    exact specializes_iff_mem_closure.1 this
  have hc : IsClosed (closure {y} : Set Y) := isClosed_closure
  haveI : QuasiSober (closure {y} : Set Y) := hc.isClosedEmbedding_subtypeVal.quasiSober
  exact Topology.topologicalKrullDim_le_of_continuous_of_specializes_injective
    (hm.restrict h.base _ _) (h.continuous.restrict hm) fun a b hab he => by
      apply Subtype.ext
      refine eq_of_specializes_of_base_eq_of_isIntegralHom h
        (hab.map continuous_subtype_val) ?_
      simpa using congrArg Subtype.val he

end KLOS.Bertini.CM

end
