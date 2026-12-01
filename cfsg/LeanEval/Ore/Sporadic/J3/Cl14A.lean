module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl14D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tabA14 : allN 10260 (fun z => Nat.beq (rT T14 z) (commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 10115 2190 18703 790 z)) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
