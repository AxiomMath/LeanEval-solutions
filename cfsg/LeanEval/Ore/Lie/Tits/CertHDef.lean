module

public import LeanEval.Ore.Lie.Tits.Kern
public import LeanEval.Ore.Lie.Tits.DataH
public import Certificates.Kernel.SporSch.Tits.Five10050K

public section

namespace CFSG.LeanEval.Ore.Tits.CertH

open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Data
open CertificateChecks.KernelSporSch

@[expose] noncomputable def QH : Nat → Nat → Nat → Nat → Nat → Nat → Bool := QWc tabH TitsF

end CFSG.LeanEval.Ore.Tits.CertH
