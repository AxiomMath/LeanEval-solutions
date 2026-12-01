module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_25_30
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL4_25_30_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 0 []) (qL4_25_30.getD 1 0) = qL4_25_30.getD 0 0 := by decide +kernel

theorem stL4_25_30_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 1 []) (qL4_25_30.getD 2 0) = qL4_25_30.getD 1 0 := by decide +kernel

theorem stL4_25_30_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 2 []) (qL4_25_30.getD 3 0) = qL4_25_30.getD 2 0 := by decide +kernel

theorem stL4_25_30_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 3 []) (qL4_25_30.getD 4 0) = qL4_25_30.getD 3 0 := by decide +kernel

theorem stL4_25_30_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 4 []) (qL4_25_30.getD 5 0) = qL4_25_30.getD 4 0 := by decide +kernel

theorem stL4_25_30_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 5 []) (qL4_25_30.getD 6 0) = qL4_25_30.getD 5 0 := by decide +kernel

theorem stL4_25_30_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 6 []) (qL4_25_30.getD 7 0) = qL4_25_30.getD 6 0 := by decide +kernel

theorem stL4_25_30_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 7 []) (qL4_25_30.getD 8 0) = qL4_25_30.getD 7 0 := by decide +kernel

theorem stL4_25_30_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 8 []) (qL4_25_30.getD 9 0) = qL4_25_30.getD 8 0 := by decide +kernel

theorem stL4_25_30_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 9 []) (qL4_25_30.getD 10 0) = qL4_25_30.getD 9 0 := by decide +kernel

theorem stL4_25_30_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 10 []) (qL4_25_30.getD 11 0) = qL4_25_30.getD 10 0 := by decide +kernel

theorem stL4_25_30_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 11 []) (qL4_25_30.getD 12 0) = qL4_25_30.getD 11 0 := by decide +kernel

theorem stL4_25_30_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 12 []) (qL4_25_30.getD 13 0) = qL4_25_30.getD 12 0 := by decide +kernel

theorem stL4_25_30_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 13 []) (qL4_25_30.getD 14 0) = qL4_25_30.getD 13 0 := by decide +kernel

theorem stL4_25_30_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 14 []) (qL4_25_30.getD 15 0) = qL4_25_30.getD 14 0 := by decide +kernel

theorem stL4_25_30_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 15 []) (qL4_25_30.getD 16 0) = qL4_25_30.getD 15 0 := by decide +kernel

theorem stL4_25_30_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 16 []) (qL4_25_30.getD 17 0) = qL4_25_30.getD 16 0 := by decide +kernel

theorem stL4_25_30_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_25_30.getD 17 []) (qL4_25_30.getD 18 0) = qL4_25_30.getD 17 0 := by decide +kernel

theorem stR4_25_30_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_25_30.getD 0 []) (qR4_25_30.getD 1 0) = qR4_25_30.getD 0 0 := by decide +kernel

theorem stR4_25_30_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_25_30.getD 1 []) (qR4_25_30.getD 2 0) = qR4_25_30.getD 1 0 := by decide +kernel

theorem evL4_25_30 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_25_30 ++ LWL_25_30) 266275 = qL4_25_30.getD 0 0 := by
  have hlen : csL_25_30.length = 18 := by decide +kernel
  have hfl : csL_25_30.flatten = XZ_25_30 ++ LWL_25_30 := by decide +kernel
  have hq : qL4_25_30.getD 18 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_25_30 (fun k => qL4_25_30.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_25_30_0, stL4_25_30_1, stL4_25_30_2, stL4_25_30_3, stL4_25_30_4, stL4_25_30_5, stL4_25_30_6, stL4_25_30_7, stL4_25_30_8, stL4_25_30_9, stL4_25_30_10, stL4_25_30_11, stL4_25_30_12, stL4_25_30_13, stL4_25_30_14, stL4_25_30_15, stL4_25_30_16, stL4_25_30_17])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_25_30 : apF (letN CFSG.KD.Fi24Net.NW) (G_25_30 ++ XZ_25_30) 266275 = qR4_25_30.getD 0 0 := by
  have hlen : csR_25_30.length = 2 := by decide +kernel
  have hfl : csR_25_30.flatten = G_25_30 ++ XZ_25_30 := by decide +kernel
  have hq : qR4_25_30.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_25_30 (fun k => qR4_25_30.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_25_30_0, stR4_25_30_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_25_30 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_25_30 ++ LWL_25_30) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_25_30 ++ XZ_25_30) 266275 := by
  rw [evL4_25_30, evR4_25_30]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
