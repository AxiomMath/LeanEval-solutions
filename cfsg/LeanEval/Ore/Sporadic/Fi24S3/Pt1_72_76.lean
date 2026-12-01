module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_72_76
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_72_76_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 0 []) (qL1_72_76.getD 1 0) = qL1_72_76.getD 0 0 := by decide +kernel

theorem stL1_72_76_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 1 []) (qL1_72_76.getD 2 0) = qL1_72_76.getD 1 0 := by decide +kernel

theorem stL1_72_76_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 2 []) (qL1_72_76.getD 3 0) = qL1_72_76.getD 2 0 := by decide +kernel

theorem stL1_72_76_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 3 []) (qL1_72_76.getD 4 0) = qL1_72_76.getD 3 0 := by decide +kernel

theorem stL1_72_76_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 4 []) (qL1_72_76.getD 5 0) = qL1_72_76.getD 4 0 := by decide +kernel

theorem stL1_72_76_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 5 []) (qL1_72_76.getD 6 0) = qL1_72_76.getD 5 0 := by decide +kernel

theorem stL1_72_76_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 6 []) (qL1_72_76.getD 7 0) = qL1_72_76.getD 6 0 := by decide +kernel

theorem stL1_72_76_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 7 []) (qL1_72_76.getD 8 0) = qL1_72_76.getD 7 0 := by decide +kernel

theorem stL1_72_76_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 8 []) (qL1_72_76.getD 9 0) = qL1_72_76.getD 8 0 := by decide +kernel

theorem stR1_72_76_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 0 []) (qR1_72_76.getD 1 0) = qR1_72_76.getD 0 0 := by decide +kernel

theorem stR1_72_76_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 1 []) (qR1_72_76.getD 2 0) = qR1_72_76.getD 1 0 := by decide +kernel

theorem stR1_72_76_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 2 []) (qR1_72_76.getD 3 0) = qR1_72_76.getD 2 0 := by decide +kernel

theorem evL1_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_76 ++ LWL_72_76) 305530 = qL1_72_76.getD 0 0 := by
  have hlen : csL_72_76.length = 9 := by decide +kernel
  have hfl : csL_72_76.flatten = XZ_72_76 ++ LWL_72_76 := by decide +kernel
  have hq : qL1_72_76.getD 9 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_72_76 (fun k => qL1_72_76.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_72_76_0, stL1_72_76_1, stL1_72_76_2, stL1_72_76_3, stL1_72_76_4, stL1_72_76_5, stL1_72_76_6, stL1_72_76_7, stL1_72_76_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (G_72_76 ++ XZ_72_76) 305530 = qR1_72_76.getD 0 0 := by
  have hlen : csR_72_76.length = 3 := by decide +kernel
  have hfl : csR_72_76.flatten = G_72_76 ++ XZ_72_76 := by decide +kernel
  have hq : qR1_72_76.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_72_76 (fun k => qR1_72_76.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_72_76_0, stR1_72_76_1, stR1_72_76_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_76 ++ LWL_72_76) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_72_76 ++ XZ_72_76) 305530 := by
  rw [evL1_72_76, evR1_72_76]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
