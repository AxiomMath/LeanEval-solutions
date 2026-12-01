module

public import LeanEval.Ore.Sporadic.McL.CheckAll
public import LeanEval.Ore.Sporadic.McL.Gp
public import LeanEval.Ore.Basic
public import CFSG.Blueprint.NativeSporadic

/-! # McL: main assembly

Combines the McL certificate chunks (`McL.Check*`) via the generic `ore_of_certs` to prove Ore's property for the model `Gp` and for the native carrier of the McLaughlin group (ATLAS p. 100).
-/

public section

namespace CFSG.LeanEval.Ore.McLS

open CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.McL

/-- Every element of the matrix model `Gp` of the McLaughlin group is a commutator. -/
theorem ore_Gp_final : commutatorSet Gp = Set.univ :=
  ore_of_certs mclFacts labInvOK_true coverOK_true TsOK_true fxOK_true repOK_all sumOK_true classOK_all
    pairOK_all

open CFSG.Blueprint.NativeSporadic in
/-- Every element of the native carrier of the McLaughlin group is a commutator. -/
theorem ore_Carrier_McL : commutatorSet (Carrier .McL) = Set.univ := by
  have e : Carrier .McL ≃* Gp := CFSG.Sporadic.McL.mclEquivJ.trans JequivGp
  exact CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv e ore_Gp_final

end CFSG.LeanEval.Ore.McLS
