module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_20_25
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL5_20_25_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 0 []) (qL5_20_25.getD 1 0) = qL5_20_25.getD 0 0 := by decide +kernel

theorem stL5_20_25_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 1 []) (qL5_20_25.getD 2 0) = qL5_20_25.getD 1 0 := by decide +kernel

theorem stL5_20_25_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 2 []) (qL5_20_25.getD 3 0) = qL5_20_25.getD 2 0 := by decide +kernel

theorem stL5_20_25_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 3 []) (qL5_20_25.getD 4 0) = qL5_20_25.getD 3 0 := by decide +kernel

theorem stL5_20_25_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 4 []) (qL5_20_25.getD 5 0) = qL5_20_25.getD 4 0 := by decide +kernel

theorem stL5_20_25_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 5 []) (qL5_20_25.getD 6 0) = qL5_20_25.getD 5 0 := by decide +kernel

theorem stL5_20_25_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 6 []) (qL5_20_25.getD 7 0) = qL5_20_25.getD 6 0 := by decide +kernel

theorem stL5_20_25_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 7 []) (qL5_20_25.getD 8 0) = qL5_20_25.getD 7 0 := by decide +kernel

theorem stL5_20_25_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 8 []) (qL5_20_25.getD 9 0) = qL5_20_25.getD 8 0 := by decide +kernel

theorem stL5_20_25_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 9 []) (qL5_20_25.getD 10 0) = qL5_20_25.getD 9 0 := by decide +kernel

theorem stL5_20_25_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 10 []) (qL5_20_25.getD 11 0) = qL5_20_25.getD 10 0 := by decide +kernel

theorem stL5_20_25_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 11 []) (qL5_20_25.getD 12 0) = qL5_20_25.getD 11 0 := by decide +kernel

theorem stL5_20_25_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 12 []) (qL5_20_25.getD 13 0) = qL5_20_25.getD 12 0 := by decide +kernel

theorem stL5_20_25_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 13 []) (qL5_20_25.getD 14 0) = qL5_20_25.getD 13 0 := by decide +kernel

theorem stL5_20_25_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 14 []) (qL5_20_25.getD 15 0) = qL5_20_25.getD 14 0 := by decide +kernel

theorem stL5_20_25_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 15 []) (qL5_20_25.getD 16 0) = qL5_20_25.getD 15 0 := by decide +kernel

theorem stL5_20_25_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 16 []) (qL5_20_25.getD 17 0) = qL5_20_25.getD 16 0 := by decide +kernel

theorem stL5_20_25_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 17 []) (qL5_20_25.getD 18 0) = qL5_20_25.getD 17 0 := by decide +kernel

theorem stL5_20_25_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 18 []) (qL5_20_25.getD 19 0) = qL5_20_25.getD 18 0 := by decide +kernel

theorem stL5_20_25_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 19 []) (qL5_20_25.getD 20 0) = qL5_20_25.getD 19 0 := by decide +kernel

theorem stL5_20_25_20 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 20 []) (qL5_20_25.getD 21 0) = qL5_20_25.getD 20 0 := by decide +kernel

theorem stL5_20_25_21 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 21 []) (qL5_20_25.getD 22 0) = qL5_20_25.getD 21 0 := by decide +kernel

theorem stL5_20_25_22 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 22 []) (qL5_20_25.getD 23 0) = qL5_20_25.getD 22 0 := by decide +kernel

theorem stL5_20_25_23 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 23 []) (qL5_20_25.getD 24 0) = qL5_20_25.getD 23 0 := by decide +kernel

theorem stL5_20_25_24 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 24 []) (qL5_20_25.getD 25 0) = qL5_20_25.getD 24 0 := by decide +kernel

theorem stL5_20_25_25 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 25 []) (qL5_20_25.getD 26 0) = qL5_20_25.getD 25 0 := by decide +kernel

theorem stL5_20_25_26 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 26 []) (qL5_20_25.getD 27 0) = qL5_20_25.getD 26 0 := by decide +kernel

theorem stL5_20_25_27 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 27 []) (qL5_20_25.getD 28 0) = qL5_20_25.getD 27 0 := by decide +kernel

theorem stL5_20_25_28 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 28 []) (qL5_20_25.getD 29 0) = qL5_20_25.getD 28 0 := by decide +kernel

theorem stL5_20_25_29 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 29 []) (qL5_20_25.getD 30 0) = qL5_20_25.getD 29 0 := by decide +kernel

theorem stL5_20_25_30 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 30 []) (qL5_20_25.getD 31 0) = qL5_20_25.getD 30 0 := by decide +kernel

theorem stL5_20_25_31 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 31 []) (qL5_20_25.getD 32 0) = qL5_20_25.getD 31 0 := by decide +kernel

theorem stL5_20_25_32 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 32 []) (qL5_20_25.getD 33 0) = qL5_20_25.getD 32 0 := by decide +kernel

theorem stL5_20_25_33 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 33 []) (qL5_20_25.getD 34 0) = qL5_20_25.getD 33 0 := by decide +kernel

theorem stL5_20_25_34 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 34 []) (qL5_20_25.getD 35 0) = qL5_20_25.getD 34 0 := by decide +kernel

theorem stL5_20_25_35 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 35 []) (qL5_20_25.getD 36 0) = qL5_20_25.getD 35 0 := by decide +kernel

theorem stL5_20_25_36 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 36 []) (qL5_20_25.getD 37 0) = qL5_20_25.getD 36 0 := by decide +kernel

theorem stL5_20_25_37 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 37 []) (qL5_20_25.getD 38 0) = qL5_20_25.getD 37 0 := by decide +kernel

theorem stL5_20_25_38 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 38 []) (qL5_20_25.getD 39 0) = qL5_20_25.getD 38 0 := by decide +kernel

theorem stL5_20_25_39 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 39 []) (qL5_20_25.getD 40 0) = qL5_20_25.getD 39 0 := by decide +kernel

theorem stL5_20_25_40 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 40 []) (qL5_20_25.getD 41 0) = qL5_20_25.getD 40 0 := by decide +kernel

theorem stL5_20_25_41 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 41 []) (qL5_20_25.getD 42 0) = qL5_20_25.getD 41 0 := by decide +kernel

theorem stL5_20_25_42 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 42 []) (qL5_20_25.getD 43 0) = qL5_20_25.getD 42 0 := by decide +kernel

theorem stR5_20_25_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 0 []) (qR5_20_25.getD 1 0) = qR5_20_25.getD 0 0 := by decide +kernel

theorem stR5_20_25_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 1 []) (qR5_20_25.getD 2 0) = qR5_20_25.getD 1 0 := by decide +kernel

theorem stR5_20_25_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 2 []) (qR5_20_25.getD 3 0) = qR5_20_25.getD 2 0 := by decide +kernel

theorem stR5_20_25_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 3 []) (qR5_20_25.getD 4 0) = qR5_20_25.getD 3 0 := by decide +kernel

theorem evL5_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_20_25 ++ LWL_20_25) 186844 = qL5_20_25.getD 0 0 := by
  have hlen : csL_20_25.length = 43 := by decide +kernel
  have hfl : csL_20_25.flatten = XZ_20_25 ++ LWL_20_25 := by decide +kernel
  have hq : qL5_20_25.getD 43 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_20_25 (fun k => qL5_20_25.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_20_25_0, stL5_20_25_1, stL5_20_25_2, stL5_20_25_3, stL5_20_25_4, stL5_20_25_5, stL5_20_25_6, stL5_20_25_7, stL5_20_25_8, stL5_20_25_9, stL5_20_25_10, stL5_20_25_11, stL5_20_25_12, stL5_20_25_13, stL5_20_25_14, stL5_20_25_15, stL5_20_25_16, stL5_20_25_17, stL5_20_25_18, stL5_20_25_19, stL5_20_25_20, stL5_20_25_21, stL5_20_25_22, stL5_20_25_23, stL5_20_25_24, stL5_20_25_25, stL5_20_25_26, stL5_20_25_27, stL5_20_25_28, stL5_20_25_29, stL5_20_25_30, stL5_20_25_31, stL5_20_25_32, stL5_20_25_33, stL5_20_25_34, stL5_20_25_35, stL5_20_25_36, stL5_20_25_37, stL5_20_25_38, stL5_20_25_39, stL5_20_25_40, stL5_20_25_41, stL5_20_25_42])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (G_20_25 ++ XZ_20_25) 186844 = qR5_20_25.getD 0 0 := by
  have hlen : csR_20_25.length = 4 := by decide +kernel
  have hfl : csR_20_25.flatten = G_20_25 ++ XZ_20_25 := by decide +kernel
  have hq : qR5_20_25.getD 4 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_20_25 (fun k => qR5_20_25.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_20_25_0, stR5_20_25_1, stR5_20_25_2, stR5_20_25_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_20_25 ++ LWL_20_25) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_20_25 ++ XZ_20_25) 186844 := by
  rw [evL5_20_25, evR5_20_25]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
