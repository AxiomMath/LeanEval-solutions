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

theorem stL3_12_13_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 0 []) (qL3_12_13.getD 1 0) = qL3_12_13.getD 0 0 := by decide +kernel

theorem stL3_12_13_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 1 []) (qL3_12_13.getD 2 0) = qL3_12_13.getD 1 0 := by decide +kernel

theorem stL3_12_13_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 2 []) (qL3_12_13.getD 3 0) = qL3_12_13.getD 2 0 := by decide +kernel

theorem stL3_12_13_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 3 []) (qL3_12_13.getD 4 0) = qL3_12_13.getD 3 0 := by decide +kernel

theorem stL3_12_13_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 4 []) (qL3_12_13.getD 5 0) = qL3_12_13.getD 4 0 := by decide +kernel

theorem stL3_12_13_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 5 []) (qL3_12_13.getD 6 0) = qL3_12_13.getD 5 0 := by decide +kernel

theorem stL3_12_13_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 6 []) (qL3_12_13.getD 7 0) = qL3_12_13.getD 6 0 := by decide +kernel

theorem stL3_12_13_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 7 []) (qL3_12_13.getD 8 0) = qL3_12_13.getD 7 0 := by decide +kernel

theorem stL3_12_13_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 8 []) (qL3_12_13.getD 9 0) = qL3_12_13.getD 8 0 := by decide +kernel

theorem stL3_12_13_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 9 []) (qL3_12_13.getD 10 0) = qL3_12_13.getD 9 0 := by decide +kernel

theorem stL3_12_13_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 10 []) (qL3_12_13.getD 11 0) = qL3_12_13.getD 10 0 := by decide +kernel

theorem stL3_12_13_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 11 []) (qL3_12_13.getD 12 0) = qL3_12_13.getD 11 0 := by decide +kernel

theorem stL3_12_13_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 12 []) (qL3_12_13.getD 13 0) = qL3_12_13.getD 12 0 := by decide +kernel

theorem stL3_12_13_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 13 []) (qL3_12_13.getD 14 0) = qL3_12_13.getD 13 0 := by decide +kernel

theorem stL3_12_13_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 14 []) (qL3_12_13.getD 15 0) = qL3_12_13.getD 14 0 := by decide +kernel

theorem stL3_12_13_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 15 []) (qL3_12_13.getD 16 0) = qL3_12_13.getD 15 0 := by decide +kernel

theorem stL3_12_13_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 16 []) (qL3_12_13.getD 17 0) = qL3_12_13.getD 16 0 := by decide +kernel

theorem stL3_12_13_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 17 []) (qL3_12_13.getD 18 0) = qL3_12_13.getD 17 0 := by decide +kernel

theorem stL3_12_13_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 18 []) (qL3_12_13.getD 19 0) = qL3_12_13.getD 18 0 := by decide +kernel

theorem stL3_12_13_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 19 []) (qL3_12_13.getD 20 0) = qL3_12_13.getD 19 0 := by decide +kernel

theorem stL3_12_13_20 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 20 []) (qL3_12_13.getD 21 0) = qL3_12_13.getD 20 0 := by decide +kernel

theorem stL3_12_13_21 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 21 []) (qL3_12_13.getD 22 0) = qL3_12_13.getD 21 0 := by decide +kernel

theorem stL3_12_13_22 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 22 []) (qL3_12_13.getD 23 0) = qL3_12_13.getD 22 0 := by decide +kernel

theorem stL3_12_13_23 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 23 []) (qL3_12_13.getD 24 0) = qL3_12_13.getD 23 0 := by decide +kernel

theorem stL3_12_13_24 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 24 []) (qL3_12_13.getD 25 0) = qL3_12_13.getD 24 0 := by decide +kernel

theorem stL3_12_13_25 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 25 []) (qL3_12_13.getD 26 0) = qL3_12_13.getD 25 0 := by decide +kernel

theorem stL3_12_13_26 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 26 []) (qL3_12_13.getD 27 0) = qL3_12_13.getD 26 0 := by decide +kernel

theorem stL3_12_13_27 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 27 []) (qL3_12_13.getD 28 0) = qL3_12_13.getD 27 0 := by decide +kernel

theorem stL3_12_13_28 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 28 []) (qL3_12_13.getD 29 0) = qL3_12_13.getD 28 0 := by decide +kernel

theorem stL3_12_13_29 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 29 []) (qL3_12_13.getD 30 0) = qL3_12_13.getD 29 0 := by decide +kernel

theorem stL3_12_13_30 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 30 []) (qL3_12_13.getD 31 0) = qL3_12_13.getD 30 0 := by decide +kernel

theorem stL3_12_13_31 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 31 []) (qL3_12_13.getD 32 0) = qL3_12_13.getD 31 0 := by decide +kernel

theorem stL3_12_13_32 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 32 []) (qL3_12_13.getD 33 0) = qL3_12_13.getD 32 0 := by decide +kernel

theorem stL3_12_13_33 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 33 []) (qL3_12_13.getD 34 0) = qL3_12_13.getD 33 0 := by decide +kernel

theorem stL3_12_13_34 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 34 []) (qL3_12_13.getD 35 0) = qL3_12_13.getD 34 0 := by decide +kernel

theorem stL3_12_13_35 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 35 []) (qL3_12_13.getD 36 0) = qL3_12_13.getD 35 0 := by decide +kernel

theorem stL3_12_13_36 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_13.getD 36 []) (qL3_12_13.getD 37 0) = qL3_12_13.getD 36 0 := by decide +kernel

theorem stR3_12_13_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_13.getD 0 []) (qR3_12_13.getD 1 0) = qR3_12_13.getD 0 0 := by decide +kernel

theorem stR3_12_13_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_13.getD 1 []) (qR3_12_13.getD 2 0) = qR3_12_13.getD 1 0 := by decide +kernel

theorem evL3_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_13 ++ LWL_12_13) 221549 = qL3_12_13.getD 0 0 := by
  have hlen : csL_12_13.length = 37 := by decide +kernel
  have hfl : csL_12_13.flatten = XZ_12_13 ++ LWL_12_13 := by decide +kernel
  have hq : qL3_12_13.getD 37 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_12_13 (fun k => qL3_12_13.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_12_13_0, stL3_12_13_1, stL3_12_13_2, stL3_12_13_3, stL3_12_13_4, stL3_12_13_5, stL3_12_13_6, stL3_12_13_7, stL3_12_13_8, stL3_12_13_9, stL3_12_13_10, stL3_12_13_11, stL3_12_13_12, stL3_12_13_13, stL3_12_13_14, stL3_12_13_15, stL3_12_13_16, stL3_12_13_17, stL3_12_13_18, stL3_12_13_19, stL3_12_13_20, stL3_12_13_21, stL3_12_13_22, stL3_12_13_23, stL3_12_13_24, stL3_12_13_25, stL3_12_13_26, stL3_12_13_27, stL3_12_13_28, stL3_12_13_29, stL3_12_13_30, stL3_12_13_31, stL3_12_13_32, stL3_12_13_33, stL3_12_13_34, stL3_12_13_35, stL3_12_13_36])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (G_12_13 ++ XZ_12_13) 221549 = qR3_12_13.getD 0 0 := by
  have hlen : csR_12_13.length = 2 := by decide +kernel
  have hfl : csR_12_13.flatten = G_12_13 ++ XZ_12_13 := by decide +kernel
  have hq : qR3_12_13.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_12_13 (fun k => qR3_12_13.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_12_13_0, stR3_12_13_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_12_13 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_13 ++ LWL_12_13) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_12_13 ++ XZ_12_13) 221549 := by
  rw [evL3_12_13, evR3_12_13]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
