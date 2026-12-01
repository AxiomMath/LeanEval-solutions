module

public import LeanEval.Ore.Lie.Tits.Kern
public import LeanEval.Ore.Lie.Tits.DataS

public section

namespace CFSG.LeanEval.Ore.Tits.CertS

open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data

@[expose] noncomputable def QS : Nat → Nat → Nat → Nat → Nat → Nat → Bool := QW tabS

end CFSG.LeanEval.Ore.Tits.CertS
