module

public import LeanEval.Ore.Lie.Tits.CertNDef
public import LeanEval.Ore.Lie.Tits.GenR
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Tits.CertN

open CertificateChecks.KernelSpor

#kst_all5r CFSG.LeanEval.Ore.Tits.CertN.M6 1755 11 24 2 16 18 21 TitsN.LR TitsN.TR QN

end CFSG.LeanEval.Ore.Tits.CertN
