module

public import LeanEval.Ore.Lie.Tits.SylowLines
public import LeanEval.Ore.Lie.Tits.DataP13
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: fixed lines of the Sylow 13-subgroup

Kernel evaluation of the fixed-line check of `Tits.SylowLines` on the data `Tits.DataP13`.
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Tits.Sylow.P13L

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsSyl CFSG.KC.PkPow
open CFSG.LeanEval.Ore.Tits.Sylow.DataP13

theorem chkLine : lineChk k W 0 = true := by
  unfold lineChk wS
  quickRfl

end CFSG.LeanEval.Ore.Tits.Sylow.P13L
