module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_12_13
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL5_12_13_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 0 []) (qL5_12_13.getD 1 0) = qL5_12_13.getD 0 0 := by decide +kernel

theorem stL5_12_13_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 1 []) (qL5_12_13.getD 2 0) = qL5_12_13.getD 1 0 := by decide +kernel

theorem stL5_12_13_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 2 []) (qL5_12_13.getD 3 0) = qL5_12_13.getD 2 0 := by decide +kernel

theorem stL5_12_13_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 3 []) (qL5_12_13.getD 4 0) = qL5_12_13.getD 3 0 := by decide +kernel

theorem stL5_12_13_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 4 []) (qL5_12_13.getD 5 0) = qL5_12_13.getD 4 0 := by decide +kernel

theorem stL5_12_13_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 5 []) (qL5_12_13.getD 6 0) = qL5_12_13.getD 5 0 := by decide +kernel

theorem stL5_12_13_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 6 []) (qL5_12_13.getD 7 0) = qL5_12_13.getD 6 0 := by decide +kernel

theorem stL5_12_13_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 7 []) (qL5_12_13.getD 8 0) = qL5_12_13.getD 7 0 := by decide +kernel

theorem stL5_12_13_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 8 []) (qL5_12_13.getD 9 0) = qL5_12_13.getD 8 0 := by decide +kernel

theorem stL5_12_13_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 9 []) (qL5_12_13.getD 10 0) = qL5_12_13.getD 9 0 := by decide +kernel

theorem stL5_12_13_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 10 []) (qL5_12_13.getD 11 0) = qL5_12_13.getD 10 0 := by decide +kernel

theorem stL5_12_13_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 11 []) (qL5_12_13.getD 12 0) = qL5_12_13.getD 11 0 := by decide +kernel

theorem stL5_12_13_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 12 []) (qL5_12_13.getD 13 0) = qL5_12_13.getD 12 0 := by decide +kernel

theorem stL5_12_13_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 13 []) (qL5_12_13.getD 14 0) = qL5_12_13.getD 13 0 := by decide +kernel

theorem stL5_12_13_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 14 []) (qL5_12_13.getD 15 0) = qL5_12_13.getD 14 0 := by decide +kernel

theorem stL5_12_13_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 15 []) (qL5_12_13.getD 16 0) = qL5_12_13.getD 15 0 := by decide +kernel

theorem stL5_12_13_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 16 []) (qL5_12_13.getD 17 0) = qL5_12_13.getD 16 0 := by decide +kernel

theorem stL5_12_13_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 17 []) (qL5_12_13.getD 18 0) = qL5_12_13.getD 17 0 := by decide +kernel

theorem stL5_12_13_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 18 []) (qL5_12_13.getD 19 0) = qL5_12_13.getD 18 0 := by decide +kernel

theorem stL5_12_13_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 19 []) (qL5_12_13.getD 20 0) = qL5_12_13.getD 19 0 := by decide +kernel

theorem stL5_12_13_20 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 20 []) (qL5_12_13.getD 21 0) = qL5_12_13.getD 20 0 := by decide +kernel

theorem stL5_12_13_21 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 21 []) (qL5_12_13.getD 22 0) = qL5_12_13.getD 21 0 := by decide +kernel

theorem stL5_12_13_22 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 22 []) (qL5_12_13.getD 23 0) = qL5_12_13.getD 22 0 := by decide +kernel

theorem stL5_12_13_23 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 23 []) (qL5_12_13.getD 24 0) = qL5_12_13.getD 23 0 := by decide +kernel

theorem stL5_12_13_24 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 24 []) (qL5_12_13.getD 25 0) = qL5_12_13.getD 24 0 := by decide +kernel

theorem stL5_12_13_25 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 25 []) (qL5_12_13.getD 26 0) = qL5_12_13.getD 25 0 := by decide +kernel

theorem stL5_12_13_26 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 26 []) (qL5_12_13.getD 27 0) = qL5_12_13.getD 26 0 := by decide +kernel

theorem stL5_12_13_27 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 27 []) (qL5_12_13.getD 28 0) = qL5_12_13.getD 27 0 := by decide +kernel

theorem stL5_12_13_28 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 28 []) (qL5_12_13.getD 29 0) = qL5_12_13.getD 28 0 := by decide +kernel

theorem stL5_12_13_29 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 29 []) (qL5_12_13.getD 30 0) = qL5_12_13.getD 29 0 := by decide +kernel

theorem stL5_12_13_30 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 30 []) (qL5_12_13.getD 31 0) = qL5_12_13.getD 30 0 := by decide +kernel

theorem stL5_12_13_31 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 31 []) (qL5_12_13.getD 32 0) = qL5_12_13.getD 31 0 := by decide +kernel

theorem stL5_12_13_32 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 32 []) (qL5_12_13.getD 33 0) = qL5_12_13.getD 32 0 := by decide +kernel

theorem stL5_12_13_33 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 33 []) (qL5_12_13.getD 34 0) = qL5_12_13.getD 33 0 := by decide +kernel

theorem stL5_12_13_34 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 34 []) (qL5_12_13.getD 35 0) = qL5_12_13.getD 34 0 := by decide +kernel

theorem stL5_12_13_35 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 35 []) (qL5_12_13.getD 36 0) = qL5_12_13.getD 35 0 := by decide +kernel

theorem stL5_12_13_36 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 36 []) (qL5_12_13.getD 37 0) = qL5_12_13.getD 36 0 := by decide +kernel

theorem stR5_12_13_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_13.getD 0 []) (qR5_12_13.getD 1 0) = qR5_12_13.getD 0 0 := by decide +kernel

theorem stR5_12_13_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_13.getD 1 []) (qR5_12_13.getD 2 0) = qR5_12_13.getD 1 0 := by decide +kernel

theorem evL5_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_13 ++ LWL_12_13) 186844 = qL5_12_13.getD 0 0 := by
  have hlen : csL_12_13.length = 37 := by decide +kernel
  have hfl : csL_12_13.flatten = XZ_12_13 ++ LWL_12_13 := by decide +kernel
  have hq : qL5_12_13.getD 37 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_12_13 (fun k => qL5_12_13.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_12_13_0, stL5_12_13_1, stL5_12_13_2, stL5_12_13_3, stL5_12_13_4, stL5_12_13_5, stL5_12_13_6, stL5_12_13_7, stL5_12_13_8, stL5_12_13_9, stL5_12_13_10, stL5_12_13_11, stL5_12_13_12, stL5_12_13_13, stL5_12_13_14, stL5_12_13_15, stL5_12_13_16, stL5_12_13_17, stL5_12_13_18, stL5_12_13_19, stL5_12_13_20, stL5_12_13_21, stL5_12_13_22, stL5_12_13_23, stL5_12_13_24, stL5_12_13_25, stL5_12_13_26, stL5_12_13_27, stL5_12_13_28, stL5_12_13_29, stL5_12_13_30, stL5_12_13_31, stL5_12_13_32, stL5_12_13_33, stL5_12_13_34, stL5_12_13_35, stL5_12_13_36])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (G_12_13 ++ XZ_12_13) 186844 = qR5_12_13.getD 0 0 := by
  have hlen : csR_12_13.length = 2 := by decide +kernel
  have hfl : csR_12_13.flatten = G_12_13 ++ XZ_12_13 := by decide +kernel
  have hq : qR5_12_13.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_12_13 (fun k => qR5_12_13.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_12_13_0, stR5_12_13_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_13 ++ LWL_12_13) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_12_13 ++ XZ_12_13) 186844 := by
  rw [evL5_12_13, evR5_12_13]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
