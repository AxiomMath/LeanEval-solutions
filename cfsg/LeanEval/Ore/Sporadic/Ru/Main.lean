module

public import LeanEval.Ore.Sporadic.Ru.CheckAll
public import LeanEval.Ore.Sporadic.Ru.Facts
public import LeanEval.Ore.Basic
public import CFSG.Sporadic.Schreier.RuIso

/-!
# Ore for the permutation model `ruP` of Ru, from the kernel-checked class-partition certificate
-/

public section

namespace CFSG.LeanEval.Ore.RuS

open CFSG.Sporadic.RuSchreier CFSG.LeanEval.Ore.CertKitFast CFSG.LeanEval.Ore.CertKitFast.Ru


theorem ruFactsP : GpFacts data ruP ruA0 ruA1 :=
  GpFacts.ofDecomp ruGen (CertData.decompOK_of_L data TsOK_true decompOKL_true)
    (le_of_eq card_ruP')

/-- every element of `ruP` is a commutator -/
theorem ore_ruP : commutatorSet ruP = Set.univ :=
  ore_of_certs ruFactsP labInvOK_true
    (CertData.coverOK_of_L data TsOK_true coverOKL_true) TsOK_true fxOK_true fc_all repOK_all
    sumOK_true classOK_all pairOK_all

end CFSG.LeanEval.Ore.RuS
