module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_44_51
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 0 []) (qL1_44_51.getD 1 0) = qL1_44_51.getD 0 0 := by decide +kernel

theorem stL1_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 1 []) (qL1_44_51.getD 2 0) = qL1_44_51.getD 1 0 := by decide +kernel

theorem stL1_44_51_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 2 []) (qL1_44_51.getD 3 0) = qL1_44_51.getD 2 0 := by decide +kernel

theorem stL1_44_51_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_51.getD 3 []) (qL1_44_51.getD 4 0) = qL1_44_51.getD 3 0 := by decide +kernel

theorem stR1_44_51_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 0 []) (qR1_44_51.getD 1 0) = qR1_44_51.getD 0 0 := by decide +kernel

theorem stR1_44_51_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_51.getD 1 []) (qR1_44_51.getD 2 0) = qR1_44_51.getD 1 0 := by decide +kernel

theorem evL1_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 305530 = qL1_44_51.getD 0 0 := by
  have hlen : csL_44_51.length = 4 := by decide +kernel
  have hfl : csL_44_51.flatten = XZ_44_51 ++ LWL_44_51 := by decide +kernel
  have hq : qL1_44_51.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_44_51 (fun k => qL1_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_44_51_0, stL1_44_51_1, stL1_44_51_2, stL1_44_51_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 305530 = qR1_44_51.getD 0 0 := by
  have hlen : csR_44_51.length = 2 := by decide +kernel
  have hfl : csR_44_51.flatten = G_44_51 ++ XZ_44_51 := by decide +kernel
  have hq : qR1_44_51.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_44_51 (fun k => qR1_44_51.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_44_51_0, stR1_44_51_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_44_51 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_51 ++ LWL_44_51) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_44_51 ++ XZ_44_51) 305530 := by
  rw [evL1_44_51, evR1_44_51]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
