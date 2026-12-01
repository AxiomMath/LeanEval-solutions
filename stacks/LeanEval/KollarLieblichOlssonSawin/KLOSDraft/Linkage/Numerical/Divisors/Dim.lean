module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure

set_option maxSynthPendingDepth 3

/-!
# `height x + coheight x = dim X` on a variety (dimension formula, Stacks 0A21)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- On an irreducible scheme locally of finite type over a field,
`dim X = dim closure {x} + dim 𝒪_{X,x} = height x + coheight x`. -/
theorem height_add_coheight_eq [IrreducibleSpace X] [LocallyOfFiniteType f] (x : X) :
    topologicalKrullDim X = ((height x : ℕ∞) : WithBot ℕ∞) + ((coheight x : ℕ∞) : WithBot ℕ∞) := by
  have h1 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x
  have h2 := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x
  have h3 := topologicalKrullDim_closure_singleton_eq_trdeg k X f x
  have h4 := topologicalKrullDim_closure_singleton_eq_height x
  have h5 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight x
  rw [h1, h2, ← h3, h4, h5]

end KLOS

end
