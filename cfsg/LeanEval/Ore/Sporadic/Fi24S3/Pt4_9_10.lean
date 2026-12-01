module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_9_10
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL4_9_10_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 0 []) (qL4_9_10.getD 1 0) = qL4_9_10.getD 0 0 := by decide +kernel

theorem stL4_9_10_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 1 []) (qL4_9_10.getD 2 0) = qL4_9_10.getD 1 0 := by decide +kernel

theorem stL4_9_10_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 2 []) (qL4_9_10.getD 3 0) = qL4_9_10.getD 2 0 := by decide +kernel

theorem stL4_9_10_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 3 []) (qL4_9_10.getD 4 0) = qL4_9_10.getD 3 0 := by decide +kernel

theorem stL4_9_10_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 4 []) (qL4_9_10.getD 5 0) = qL4_9_10.getD 4 0 := by decide +kernel

theorem stL4_9_10_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 5 []) (qL4_9_10.getD 6 0) = qL4_9_10.getD 5 0 := by decide +kernel

theorem stL4_9_10_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 6 []) (qL4_9_10.getD 7 0) = qL4_9_10.getD 6 0 := by decide +kernel

theorem stL4_9_10_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 7 []) (qL4_9_10.getD 8 0) = qL4_9_10.getD 7 0 := by decide +kernel

theorem stL4_9_10_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 8 []) (qL4_9_10.getD 9 0) = qL4_9_10.getD 8 0 := by decide +kernel

theorem stL4_9_10_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 9 []) (qL4_9_10.getD 10 0) = qL4_9_10.getD 9 0 := by decide +kernel

theorem stL4_9_10_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 10 []) (qL4_9_10.getD 11 0) = qL4_9_10.getD 10 0 := by decide +kernel

theorem stL4_9_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 11 []) (qL4_9_10.getD 12 0) = qL4_9_10.getD 11 0 := by decide +kernel

theorem stL4_9_10_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 12 []) (qL4_9_10.getD 13 0) = qL4_9_10.getD 12 0 := by decide +kernel

theorem stL4_9_10_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 13 []) (qL4_9_10.getD 14 0) = qL4_9_10.getD 13 0 := by decide +kernel

theorem stL4_9_10_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 14 []) (qL4_9_10.getD 15 0) = qL4_9_10.getD 14 0 := by decide +kernel

theorem stL4_9_10_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 15 []) (qL4_9_10.getD 16 0) = qL4_9_10.getD 15 0 := by decide +kernel

theorem stL4_9_10_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 16 []) (qL4_9_10.getD 17 0) = qL4_9_10.getD 16 0 := by decide +kernel

theorem stL4_9_10_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 17 []) (qL4_9_10.getD 18 0) = qL4_9_10.getD 17 0 := by decide +kernel

theorem stL4_9_10_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 18 []) (qL4_9_10.getD 19 0) = qL4_9_10.getD 18 0 := by decide +kernel

theorem stL4_9_10_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 19 []) (qL4_9_10.getD 20 0) = qL4_9_10.getD 19 0 := by decide +kernel

theorem stL4_9_10_20 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 20 []) (qL4_9_10.getD 21 0) = qL4_9_10.getD 20 0 := by decide +kernel

theorem stL4_9_10_21 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 21 []) (qL4_9_10.getD 22 0) = qL4_9_10.getD 21 0 := by decide +kernel

theorem stL4_9_10_22 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 22 []) (qL4_9_10.getD 23 0) = qL4_9_10.getD 22 0 := by decide +kernel

theorem stL4_9_10_23 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 23 []) (qL4_9_10.getD 24 0) = qL4_9_10.getD 23 0 := by decide +kernel

theorem stL4_9_10_24 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 24 []) (qL4_9_10.getD 25 0) = qL4_9_10.getD 24 0 := by decide +kernel

theorem stL4_9_10_25 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 25 []) (qL4_9_10.getD 26 0) = qL4_9_10.getD 25 0 := by decide +kernel

theorem stL4_9_10_26 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 26 []) (qL4_9_10.getD 27 0) = qL4_9_10.getD 26 0 := by decide +kernel

theorem stL4_9_10_27 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 27 []) (qL4_9_10.getD 28 0) = qL4_9_10.getD 27 0 := by decide +kernel

theorem stL4_9_10_28 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 28 []) (qL4_9_10.getD 29 0) = qL4_9_10.getD 28 0 := by decide +kernel

theorem stL4_9_10_29 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 29 []) (qL4_9_10.getD 30 0) = qL4_9_10.getD 29 0 := by decide +kernel

theorem stL4_9_10_30 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 30 []) (qL4_9_10.getD 31 0) = qL4_9_10.getD 30 0 := by decide +kernel

theorem stL4_9_10_31 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 31 []) (qL4_9_10.getD 32 0) = qL4_9_10.getD 31 0 := by decide +kernel

theorem stL4_9_10_32 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 32 []) (qL4_9_10.getD 33 0) = qL4_9_10.getD 32 0 := by decide +kernel

theorem stL4_9_10_33 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 33 []) (qL4_9_10.getD 34 0) = qL4_9_10.getD 33 0 := by decide +kernel

theorem stL4_9_10_34 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 34 []) (qL4_9_10.getD 35 0) = qL4_9_10.getD 34 0 := by decide +kernel

theorem stL4_9_10_35 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 35 []) (qL4_9_10.getD 36 0) = qL4_9_10.getD 35 0 := by decide +kernel

theorem stL4_9_10_36 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 36 []) (qL4_9_10.getD 37 0) = qL4_9_10.getD 36 0 := by decide +kernel

theorem stL4_9_10_37 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 37 []) (qL4_9_10.getD 38 0) = qL4_9_10.getD 37 0 := by decide +kernel

theorem stL4_9_10_38 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 38 []) (qL4_9_10.getD 39 0) = qL4_9_10.getD 38 0 := by decide +kernel

theorem stL4_9_10_39 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 39 []) (qL4_9_10.getD 40 0) = qL4_9_10.getD 39 0 := by decide +kernel

theorem stL4_9_10_40 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 40 []) (qL4_9_10.getD 41 0) = qL4_9_10.getD 40 0 := by decide +kernel

theorem stL4_9_10_41 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_10.getD 41 []) (qL4_9_10.getD 42 0) = qL4_9_10.getD 41 0 := by decide +kernel

theorem stR4_9_10_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_10.getD 0 []) (qR4_9_10.getD 1 0) = qR4_9_10.getD 0 0 := by decide +kernel

theorem stR4_9_10_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_10.getD 1 []) (qR4_9_10.getD 2 0) = qR4_9_10.getD 1 0 := by decide +kernel

theorem stR4_9_10_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_10.getD 2 []) (qR4_9_10.getD 3 0) = qR4_9_10.getD 2 0 := by decide +kernel

theorem evL4_9_10 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_10 ++ LWL_9_10) 266275 = qL4_9_10.getD 0 0 := by
  have hlen : csL_9_10.length = 42 := by decide +kernel
  have hfl : csL_9_10.flatten = XZ_9_10 ++ LWL_9_10 := by decide +kernel
  have hq : qL4_9_10.getD 42 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_9_10 (fun k => qL4_9_10.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_9_10_0, stL4_9_10_1, stL4_9_10_2, stL4_9_10_3, stL4_9_10_4, stL4_9_10_5, stL4_9_10_6, stL4_9_10_7, stL4_9_10_8, stL4_9_10_9, stL4_9_10_10, stL4_9_10_11, stL4_9_10_12, stL4_9_10_13, stL4_9_10_14, stL4_9_10_15, stL4_9_10_16, stL4_9_10_17, stL4_9_10_18, stL4_9_10_19, stL4_9_10_20, stL4_9_10_21, stL4_9_10_22, stL4_9_10_23, stL4_9_10_24, stL4_9_10_25, stL4_9_10_26, stL4_9_10_27, stL4_9_10_28, stL4_9_10_29, stL4_9_10_30, stL4_9_10_31, stL4_9_10_32, stL4_9_10_33, stL4_9_10_34, stL4_9_10_35, stL4_9_10_36, stL4_9_10_37, stL4_9_10_38, stL4_9_10_39, stL4_9_10_40, stL4_9_10_41])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_9_10 : apF (letN CFSG.KD.Fi24Net.NW) (G_9_10 ++ XZ_9_10) 266275 = qR4_9_10.getD 0 0 := by
  have hlen : csR_9_10.length = 3 := by decide +kernel
  have hfl : csR_9_10.flatten = G_9_10 ++ XZ_9_10 := by decide +kernel
  have hq : qR4_9_10.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_9_10 (fun k => qR4_9_10.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_9_10_0, stR4_9_10_1, stR4_9_10_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_9_10 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_10 ++ LWL_9_10) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_9_10 ++ XZ_9_10) 266275 := by
  rw [evL4_9_10, evR4_9_10]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
