module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs

set_option maxSynthPendingDepth 3

/-!
# A closed point is not of codimension one on a variety of dimension `≥ 2`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GeomInt

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem topologicalKrullDim_singleton_eq_zero (x : X) :
    topologicalKrullDim ({x} : Set X) = 0 := by
  haveI : Subsingleton ({x} : Set X) := Set.subsingleton_singleton.coe_sort
  haveI : Nonempty ({x} : Set X) := ⟨⟨x, rfl⟩⟩
  exact topologicalKrullDim_eq_zero_of_discreteTopology_nonempty

theorem closed_point_ne_codimOne [IsIntegral X] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (x₀ : X) (hcl : IsClosed ({x₀} : Set X))
    (y : CodimOne X) : y.1 ≠ x₀ := by
  intro h
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have := KLOS.Bertini.CM.dim_closure_add_coheight f y.1
  rw [y.2, h, hcl.closure_eq, topologicalKrullDim_singleton_eq_zero, hdX] at this
  norm_num at this
  exact_mod_cast (by omega : (d + 1 : ℕ) ≠ 1) (by exact_mod_cast this.symm)

end KLOS.NicePencil.GeomInt

end
