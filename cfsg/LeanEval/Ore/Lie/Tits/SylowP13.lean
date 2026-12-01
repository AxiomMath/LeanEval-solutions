module

public import LeanEval.Ore.Lie.Tits.SylowChk
public import LeanEval.Ore.Lie.Tits.DataP13
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Tits group: Sylow 13-subgroup data check

Kernel evaluation of the table checks of `Tits.SylowChk` on the data `Tits.DataP13`.
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Tits.Sylow.P13

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.SporSch
open CertificateChecks.KernelSpor CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.TitsAbel
open CFSG.LeanEval.Ore.Tits.Kern CFSG.LeanEval.Ore.Tits.Sylow.DataP13

theorem chk : finSubOK k W XL M I = true := by
  unfold finSubOK okX wordEqK
  quickRfl

theorem chkComm : allN k (fun i => commP (nthN XL i) (nthW Wa i) (nthW Wb i)) = true := by
  unfold commP okWd wordEqK
  quickRfl

theorem chkFix : allN k (fun i => Bool.rec (motive := fun _ => Bool)
    (Nat.beq (cntK 1755 (fun p => Nat.beq (pgR (nthN XL i) p) p)) 0) true (Nat.beq i 0)) = true := by
  quickRfl

end CFSG.LeanEval.Ore.Tits.Sylow.P13
