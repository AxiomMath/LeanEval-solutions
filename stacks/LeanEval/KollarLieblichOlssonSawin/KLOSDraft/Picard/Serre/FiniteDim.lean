module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep

set_option maxSynthPendingDepth 3

/-!
# Serre finiteness (S2): `Γ(X, F)` is finite dimensional for coherent `F` on a proper `X / k`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Serre

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **(S2)** The `k`-vector space of global sections of a coherent module on a proper `k`-scheme
is finite dimensional. -/
theorem finiteDimensional_globalSections (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules)
    [F.IsCoherent] : FiniteDimensional k (Stacks.Bertini.globalSections k f F) :=
  haveI := AlgebraicGeometry.finiteDimensional_globalSectionsOverField k f F
  LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f F).symm

end KLOS.Serre

end
