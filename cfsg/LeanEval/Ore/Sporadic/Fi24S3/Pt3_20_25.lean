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

theorem stL3_20_25_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 0 []) (qL3_20_25.getD 1 0) = qL3_20_25.getD 0 0 := by decide +kernel

theorem stL3_20_25_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 1 []) (qL3_20_25.getD 2 0) = qL3_20_25.getD 1 0 := by decide +kernel

theorem stL3_20_25_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 2 []) (qL3_20_25.getD 3 0) = qL3_20_25.getD 2 0 := by decide +kernel

theorem stL3_20_25_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 3 []) (qL3_20_25.getD 4 0) = qL3_20_25.getD 3 0 := by decide +kernel

theorem stL3_20_25_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 4 []) (qL3_20_25.getD 5 0) = qL3_20_25.getD 4 0 := by decide +kernel

theorem stL3_20_25_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 5 []) (qL3_20_25.getD 6 0) = qL3_20_25.getD 5 0 := by decide +kernel

theorem stL3_20_25_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 6 []) (qL3_20_25.getD 7 0) = qL3_20_25.getD 6 0 := by decide +kernel

theorem stL3_20_25_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 7 []) (qL3_20_25.getD 8 0) = qL3_20_25.getD 7 0 := by decide +kernel

theorem stL3_20_25_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 8 []) (qL3_20_25.getD 9 0) = qL3_20_25.getD 8 0 := by decide +kernel

theorem stL3_20_25_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 9 []) (qL3_20_25.getD 10 0) = qL3_20_25.getD 9 0 := by decide +kernel

theorem stL3_20_25_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 10 []) (qL3_20_25.getD 11 0) = qL3_20_25.getD 10 0 := by decide +kernel

theorem stL3_20_25_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 11 []) (qL3_20_25.getD 12 0) = qL3_20_25.getD 11 0 := by decide +kernel

theorem stL3_20_25_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 12 []) (qL3_20_25.getD 13 0) = qL3_20_25.getD 12 0 := by decide +kernel

theorem stL3_20_25_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 13 []) (qL3_20_25.getD 14 0) = qL3_20_25.getD 13 0 := by decide +kernel

theorem stL3_20_25_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 14 []) (qL3_20_25.getD 15 0) = qL3_20_25.getD 14 0 := by decide +kernel

theorem stL3_20_25_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 15 []) (qL3_20_25.getD 16 0) = qL3_20_25.getD 15 0 := by decide +kernel

theorem stL3_20_25_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 16 []) (qL3_20_25.getD 17 0) = qL3_20_25.getD 16 0 := by decide +kernel

theorem stL3_20_25_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 17 []) (qL3_20_25.getD 18 0) = qL3_20_25.getD 17 0 := by decide +kernel

theorem stL3_20_25_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 18 []) (qL3_20_25.getD 19 0) = qL3_20_25.getD 18 0 := by decide +kernel

theorem stL3_20_25_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 19 []) (qL3_20_25.getD 20 0) = qL3_20_25.getD 19 0 := by decide +kernel

theorem stL3_20_25_20 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 20 []) (qL3_20_25.getD 21 0) = qL3_20_25.getD 20 0 := by decide +kernel

theorem stL3_20_25_21 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 21 []) (qL3_20_25.getD 22 0) = qL3_20_25.getD 21 0 := by decide +kernel

theorem stL3_20_25_22 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 22 []) (qL3_20_25.getD 23 0) = qL3_20_25.getD 22 0 := by decide +kernel

theorem stL3_20_25_23 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 23 []) (qL3_20_25.getD 24 0) = qL3_20_25.getD 23 0 := by decide +kernel

theorem stL3_20_25_24 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 24 []) (qL3_20_25.getD 25 0) = qL3_20_25.getD 24 0 := by decide +kernel

theorem stL3_20_25_25 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 25 []) (qL3_20_25.getD 26 0) = qL3_20_25.getD 25 0 := by decide +kernel

theorem stL3_20_25_26 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 26 []) (qL3_20_25.getD 27 0) = qL3_20_25.getD 26 0 := by decide +kernel

theorem stL3_20_25_27 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 27 []) (qL3_20_25.getD 28 0) = qL3_20_25.getD 27 0 := by decide +kernel

theorem stL3_20_25_28 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 28 []) (qL3_20_25.getD 29 0) = qL3_20_25.getD 28 0 := by decide +kernel

theorem stL3_20_25_29 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 29 []) (qL3_20_25.getD 30 0) = qL3_20_25.getD 29 0 := by decide +kernel

theorem stL3_20_25_30 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 30 []) (qL3_20_25.getD 31 0) = qL3_20_25.getD 30 0 := by decide +kernel

theorem stL3_20_25_31 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 31 []) (qL3_20_25.getD 32 0) = qL3_20_25.getD 31 0 := by decide +kernel

theorem stL3_20_25_32 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 32 []) (qL3_20_25.getD 33 0) = qL3_20_25.getD 32 0 := by decide +kernel

theorem stL3_20_25_33 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 33 []) (qL3_20_25.getD 34 0) = qL3_20_25.getD 33 0 := by decide +kernel

theorem stL3_20_25_34 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 34 []) (qL3_20_25.getD 35 0) = qL3_20_25.getD 34 0 := by decide +kernel

theorem stL3_20_25_35 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 35 []) (qL3_20_25.getD 36 0) = qL3_20_25.getD 35 0 := by decide +kernel

theorem stL3_20_25_36 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 36 []) (qL3_20_25.getD 37 0) = qL3_20_25.getD 36 0 := by decide +kernel

theorem stL3_20_25_37 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 37 []) (qL3_20_25.getD 38 0) = qL3_20_25.getD 37 0 := by decide +kernel

theorem stL3_20_25_38 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 38 []) (qL3_20_25.getD 39 0) = qL3_20_25.getD 38 0 := by decide +kernel

theorem stL3_20_25_39 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 39 []) (qL3_20_25.getD 40 0) = qL3_20_25.getD 39 0 := by decide +kernel

theorem stL3_20_25_40 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 40 []) (qL3_20_25.getD 41 0) = qL3_20_25.getD 40 0 := by decide +kernel

theorem stL3_20_25_41 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 41 []) (qL3_20_25.getD 42 0) = qL3_20_25.getD 41 0 := by decide +kernel

theorem stL3_20_25_42 : apF (letN CFSG.KD.Fi24Net.NW) (csL_20_25.getD 42 []) (qL3_20_25.getD 43 0) = qL3_20_25.getD 42 0 := by decide +kernel

theorem stR3_20_25_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 0 []) (qR3_20_25.getD 1 0) = qR3_20_25.getD 0 0 := by decide +kernel

theorem stR3_20_25_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 1 []) (qR3_20_25.getD 2 0) = qR3_20_25.getD 1 0 := by decide +kernel

theorem stR3_20_25_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 2 []) (qR3_20_25.getD 3 0) = qR3_20_25.getD 2 0 := by decide +kernel

theorem stR3_20_25_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_20_25.getD 3 []) (qR3_20_25.getD 4 0) = qR3_20_25.getD 3 0 := by decide +kernel

theorem evL3_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_20_25 ++ LWL_20_25) 221549 = qL3_20_25.getD 0 0 := by
  have hlen : csL_20_25.length = 43 := by decide +kernel
  have hfl : csL_20_25.flatten = XZ_20_25 ++ LWL_20_25 := by decide +kernel
  have hq : qL3_20_25.getD 43 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_20_25 (fun k => qL3_20_25.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_20_25_0, stL3_20_25_1, stL3_20_25_2, stL3_20_25_3, stL3_20_25_4, stL3_20_25_5, stL3_20_25_6, stL3_20_25_7, stL3_20_25_8, stL3_20_25_9, stL3_20_25_10, stL3_20_25_11, stL3_20_25_12, stL3_20_25_13, stL3_20_25_14, stL3_20_25_15, stL3_20_25_16, stL3_20_25_17, stL3_20_25_18, stL3_20_25_19, stL3_20_25_20, stL3_20_25_21, stL3_20_25_22, stL3_20_25_23, stL3_20_25_24, stL3_20_25_25, stL3_20_25_26, stL3_20_25_27, stL3_20_25_28, stL3_20_25_29, stL3_20_25_30, stL3_20_25_31, stL3_20_25_32, stL3_20_25_33, stL3_20_25_34, stL3_20_25_35, stL3_20_25_36, stL3_20_25_37, stL3_20_25_38, stL3_20_25_39, stL3_20_25_40, stL3_20_25_41, stL3_20_25_42])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (G_20_25 ++ XZ_20_25) 221549 = qR3_20_25.getD 0 0 := by
  have hlen : csR_20_25.length = 4 := by decide +kernel
  have hfl : csR_20_25.flatten = G_20_25 ++ XZ_20_25 := by decide +kernel
  have hq : qR3_20_25.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_20_25 (fun k => qR3_20_25.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_20_25_0, stR3_20_25_1, stR3_20_25_2, stR3_20_25_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_20_25 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_20_25 ++ LWL_20_25) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_20_25 ++ XZ_20_25) 221549 := by
  rw [evL3_20_25, evR3_20_25]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
