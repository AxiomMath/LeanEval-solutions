module

public import LeanEval.Ore.Lie.Tits.CertHDef
public import LeanEval.Ore.Lie.Tits.GenR
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Tits.CertH

open CertificateChecks.KernelSpor

#kst_all5r CFSG.LeanEval.Ore.Tits.CertH.M1 1755 11 10 8 8 5 10 TitsH.LR TitsH.TR QH

end CFSG.LeanEval.Ore.Tits.CertH
