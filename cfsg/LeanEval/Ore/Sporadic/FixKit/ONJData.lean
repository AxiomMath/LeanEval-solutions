module

public import Certificates.Kernel.Sporadic.ON2.Neg
public import Certificates.Kernel.Sporadic.ON2.Data
public import LeanEval.Ore.Sporadic.FixKit.Defs
import LeanEval.Ore.Sporadic.FixKit.Cmd
import CFSG.Certificates.Kernel.Common.Benes
meta import Certificates.Kernel.Sporadic.ON2.Neg
meta import Certificates.Kernel.Sporadic.ON2.Data
meta import Lean

/-! Tables of the ON action on the 245520 vectors by the generators `ga, gb` of `J`, their inverses and the
negation `ι`: columns `0 = ga`, `1 = ga⁻¹`, `2 = gb`, `3 = gb⁻¹`, `4 = ι`. -/

public section

namespace FixKit.ONJ

meta def invArr (a : Array Nat) : Array Nat := Id.run do
  let mut r := Array.replicate a.size 0
  for i in [0:a.size] do r := r.set! a[i]! i
  return r

meta def tabA : Array Nat := CertificateChecks.KernelSpor.ON2.orbM.alpha.map (·.toNat)
meta def tabB : Array Nat := CertificateChecks.KernelSpor.ON2.orbM.beta.map (·.toNat)

meta def allM : Array Nat :=
  tabA ++ invArr tabA ++ tabB ++ invArr tabB ++ CertificateChecks.KernelSpor.ON2.negM

#fixkit_tables FixKit.ONJ.R allM 245520 5

#fixkit_count allM 245520 [0, 1]
#fixkit_count allM 245520 [4]
#fixkit_count allM 245520 [0, 2, 3, 2, 1, 3]
#fixkit_count allM 245520 [4, 0, 2, 3, 2, 1, 3]

#kc_benes FixKit.ONJ M 0 5 18 fun _ c => colPlK 18 245520 32 (
  match c with | 0 => R0 | 1 => R1 | 2 => R2 | 3 => R3 | _ => R4) 0

end FixKit.ONJ
