module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local

set_option maxSynthPendingDepth 3

/-!
# Constants lie in every local ring
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem algebraMap_mem_locRing (c : k) (x : X) :
    letI := functionFieldAlgebra f
    algebraMap k X.functionField c ∈ locRing x := by
  letI := functionFieldAlgebra f
  refine ⟨X.presheaf.germ ⊤ x trivial (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)), ?_⟩
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have := Scheme.algebraMap_germ_eq_germToFunctionField X (U := ⊤) (x := x) trivial
  rw [this]
  rfl

end KLOS.FibresB

end
