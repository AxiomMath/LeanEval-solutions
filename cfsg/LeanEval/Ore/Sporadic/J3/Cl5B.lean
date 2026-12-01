module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl5D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tabB5 : allN 10260 (fun z => Nat.beq (rT T5 (z + 10260)) (commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 12828 2217 2621 641 (z + 10260))) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
