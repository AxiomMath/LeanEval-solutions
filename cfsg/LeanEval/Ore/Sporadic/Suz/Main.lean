module

public import LeanEval.Ore.Sporadic.Suz.CheckAll
public import LeanEval.Ore.Sporadic.Suz.Facts
public import LeanEval.Ore.Basic
public import CFSG.Blueprint.NativeSporadic

/-! # Suz: main assembly

Feeds the assembled certificates of `Suz.CheckAll` into the generic `ore_of_certs` to show that the matrix model `Gp` of Suz has all elements commutators, and transports the result to the native carrier (ATLAS p. 131).
-/

public section

namespace CFSG.LeanEval.Ore.SuzS

open CFSG.LeanEval.Ore.CertKitFast CFSG.LeanEval.Ore.CertKitFast.Suz CFSG.Sporadic.SuzOddCore

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The structural facts about `Gp` (generation by `Ag, Bg`, order bound) needed by `ore_of_certs`. -/
theorem suzFacts : GpFacts data Gp Ag Bg :=
  GpFacts.ofDecomp suzGen (CertData.decompOK_of_L data TsOK_true decompOKL_true)
    (le_of_eq card_Gp)

/-- Every element of the matrix model `Gp` of the Suzuki group is a commutator. -/
theorem ore_Gp_final : commutatorSet Gp = Set.univ :=
  ore_of_certs suzFacts labInvOK_true
    (CertData.coverOK_of_L data TsOK_true coverOKL_true) TsOK_true fxOK_true fc_all repOK_all
    sumOK_true classOK_all pairOK_all

open CFSG.Blueprint.NativeSporadic in
/-- Every element of the native carrier of the Suzuki group is a commutator. -/
theorem ore_Carrier_Suz : commutatorSet (Carrier .Suz) = Set.univ := by
  have e : Carrier .Suz ≃* Gp := suzEquivM.trans (MulEquiv.subgroupMap (MulAut.conj ρ0) suzM)
  exact CFSG.LeanEval.Ore.commutatorSet_eq_univ_of_mulEquiv e ore_Gp_final

end CFSG.LeanEval.Ore.SuzS
