module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# The canonical `k`-structure of an `NPVar`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

variable [IsIntegral X]

/-- The canonical `k`-structure of an `NPVar`, with structure morphism `f` itself. -/
def kStr (hX : NPVar X k f) : @KStr X _ k _ (functionFieldAlgebra f) := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  haveI : PerfectField k := PerfectField.ofCharZero
  exact ⟨f, hX.proj, geometricallyReduced_of_isReduced f,
    Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX, fun c => rfl⟩

theorem kStr_g (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    (kStr hX).g = f := rfl

end KLOS.FreshPair

end
