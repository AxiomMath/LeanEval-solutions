module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl9D

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tabB9 : allN 10260 (fun z => Nat.beq (rT T9 (z + 10260)) (commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 14513 1923 4719 1858 (z + 10260))) = true := by
  decide +kernel

end CertificateChecks.KernelSpor.J3CGlue
