module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NodesLntAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWE2Dim

set_option maxSynthPendingDepth 3

/-!
# `k̄ ⊗_k k[X]_h` has Krull dimension `≤ 1`
-/

@[expose] public noncomputable section

open Polynomial TensorProduct

universe u

namespace KLOS.Descent

/-- For `h ≠ 0` in `k[X]` and any field extension `k̄/k`, the ring `k̄ ⊗[k] k[X]_h` has Krull dimension
`≤ 1`.  Route: `k̄ ⊗[k] k[X]_h ≅ k̄[X]_h` (`polyEquivTensor`, localization commutes with base
change: `IsLocalization` of `Algebra.TensorProduct`, cf. `isDomain_tensor`/`bar_smooth` in
KLOSDraft/Arithmetic/Descent for the same identification), a localization of the PID `k̄[X]`
(`Ring.KrullDimLE` of a localization: `ringKrullDim_localization_le`-type lemmas;
`Polynomial.ringKrullDim_of_isNoetherianRing`/`IsPrincipalIdealRing` dimension `≤ 1`). -/
theorem krullDimLE_one_tensor_away {k : Type u} [Field k] (h : k[X]) (hh : h ≠ 0)
    (kbar : Type u) [Field kbar] [Algebra k kbar] :
    Ring.KrullDimLE 1 (kbar ⊗[k] Localization.Away h) :=
  (Ring.krullDimLE_iff (R := kbar ⊗[k] Localization.Away h) (n := 1)).mpr
    (KLOS.Descent.WE2.ringKrullDim_tensor_away_le hh kbar)

end KLOS.Descent

end
