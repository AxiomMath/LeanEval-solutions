module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.Maximal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# Basic API for the valuation-theoretic pencil data (cluster P-core, `FibresA`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencils

section
variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem NPVar.compactSpace (hX : NPVar X k f) : CompactSpace X := by
  exact compactSpace_of_isProjectiveHom hX.proj

end

section
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {k : Type u} [Field k] [Algebra k X.functionField]

/-- Membership in the trace ring at a point of codimension one, through the valuation. -/
theorem mem_pencilRing_iff (F : IntermediateField k X.functionField) (y : CodimOne X)
    (z : X.functionField) :
    z ∈ pencilRing F y.1 ↔ z ∈ F ∧ Scheme.valuationAt y.1 y.2 z ≤ 1 := by
  unfold pencilRing
  rw [Subring.mem_inf, Scheme.valuationAt_le_one_iff y.2 z]
  rfl

end

end KLOS.Pencils

end
