module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_25_29
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL1_25_29_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 0 []) (qL1_25_29.getD 1 0) = qL1_25_29.getD 0 0 := by decide +kernel

theorem stL1_25_29_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 1 []) (qL1_25_29.getD 2 0) = qL1_25_29.getD 1 0 := by decide +kernel

theorem stL1_25_29_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 2 []) (qL1_25_29.getD 3 0) = qL1_25_29.getD 2 0 := by decide +kernel

theorem stL1_25_29_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 3 []) (qL1_25_29.getD 4 0) = qL1_25_29.getD 3 0 := by decide +kernel

theorem stL1_25_29_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 4 []) (qL1_25_29.getD 5 0) = qL1_25_29.getD 4 0 := by decide +kernel

theorem stL1_25_29_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 5 []) (qL1_25_29.getD 6 0) = qL1_25_29.getD 5 0 := by decide +kernel

theorem stL1_25_29_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 6 []) (qL1_25_29.getD 7 0) = qL1_25_29.getD 6 0 := by decide +kernel

theorem stL1_25_29_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 7 []) (qL1_25_29.getD 8 0) = qL1_25_29.getD 7 0 := by decide +kernel

theorem stL1_25_29_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 8 []) (qL1_25_29.getD 9 0) = qL1_25_29.getD 8 0 := by decide +kernel

theorem stL1_25_29_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 9 []) (qL1_25_29.getD 10 0) = qL1_25_29.getD 9 0 := by decide +kernel

theorem stL1_25_29_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 10 []) (qL1_25_29.getD 11 0) = qL1_25_29.getD 10 0 := by decide +kernel

theorem stL1_25_29_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 11 []) (qL1_25_29.getD 12 0) = qL1_25_29.getD 11 0 := by decide +kernel

theorem stL1_25_29_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 12 []) (qL1_25_29.getD 13 0) = qL1_25_29.getD 12 0 := by decide +kernel

theorem stL1_25_29_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 13 []) (qL1_25_29.getD 14 0) = qL1_25_29.getD 13 0 := by decide +kernel

theorem stL1_25_29_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_29.getD 14 []) (qL1_25_29.getD 15 0) = qL1_25_29.getD 14 0 := by decide +kernel

theorem stR1_25_29_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_25_29.getD 0 []) (qR1_25_29.getD 1 0) = qR1_25_29.getD 0 0 := by decide +kernel

theorem stR1_25_29_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_25_29.getD 1 []) (qR1_25_29.getD 2 0) = qR1_25_29.getD 1 0 := by decide +kernel

theorem evL1_25_29 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_25_29 ++ LWL_25_29) 305530 = qL1_25_29.getD 0 0 := by
  have hlen : csL_25_29.length = 15 := by decide +kernel
  have hfl : csL_25_29.flatten = XZ_25_29 ++ LWL_25_29 := by decide +kernel
  have hq : qL1_25_29.getD 15 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_25_29 (fun k => qL1_25_29.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_25_29_0, stL1_25_29_1, stL1_25_29_2, stL1_25_29_3, stL1_25_29_4, stL1_25_29_5, stL1_25_29_6, stL1_25_29_7, stL1_25_29_8, stL1_25_29_9, stL1_25_29_10, stL1_25_29_11, stL1_25_29_12, stL1_25_29_13, stL1_25_29_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_25_29 : apF (letN CFSG.KD.Fi24Net.NW) (G_25_29 ++ XZ_25_29) 305530 = qR1_25_29.getD 0 0 := by
  have hlen : csR_25_29.length = 2 := by decide +kernel
  have hfl : csR_25_29.flatten = G_25_29 ++ XZ_25_29 := by decide +kernel
  have hq : qR1_25_29.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_25_29 (fun k => qR1_25_29.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_25_29_0, stR1_25_29_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_25_29 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_25_29 ++ LWL_25_29) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_25_29 ++ XZ_25_29) 305530 := by
  rw [evL1_25_29, evR1_25_29]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
