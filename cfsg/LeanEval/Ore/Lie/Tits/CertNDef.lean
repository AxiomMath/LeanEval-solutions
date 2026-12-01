module

public import LeanEval.Ore.Lie.Tits.Kern
public import LeanEval.Ore.Lie.Tits.DataN

public section

namespace CFSG.LeanEval.Ore.Tits.CertN

open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data
open CertificateChecks.KernelSporSch

@[expose] noncomputable def QN : Nat → Nat → Nat → Nat → Nat → Nat → Bool := QWc tabN TitsT

end CFSG.LeanEval.Ore.Tits.CertN
