module

public import CFSG.Blueprint.NativeSporadic
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.HS.HSFinal

/-! # HS: native carrier

Transports Ore's property from the model `G0` to the native carrier of HS.
-/

public section

namespace CFSG.LeanEval.Ore.HS

/-- Every element of the native carrier of the Higman–Sims group is a commutator. -/
theorem ore_native : commutatorSet CFSG.Blueprint.NativeSporadic.HS = Set.univ :=
  @commutatorSet_eq_univ_of_mulEquiv CFSG.Blueprint.NativeSporadic.HS G0 _ _ nativeEquivG0 ore_G0

end CFSG.LeanEval.Ore.HS
