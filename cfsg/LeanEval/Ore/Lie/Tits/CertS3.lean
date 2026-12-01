module

public import LeanEval.Ore.Lie.Tits.CertSDef
public import LeanEval.Ore.Lie.Tits.GenR
import CFSG.Certificates.Kernel.Common.Harness

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Tits.CertS

open CertificateChecks.KernelSpor

#kst_all5r CFSG.LeanEval.Ore.Tits.CertS.M3 1755 11 8 2 16 3 4 TitsS.LR TitsS.TR QS

end CFSG.LeanEval.Ore.Tits.CertS
