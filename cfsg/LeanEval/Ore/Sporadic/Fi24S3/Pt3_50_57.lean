module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_50_57
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL3_50_57_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 0 []) (qL3_50_57.getD 1 0) = qL3_50_57.getD 0 0 := by decide +kernel

theorem stL3_50_57_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 1 []) (qL3_50_57.getD 2 0) = qL3_50_57.getD 1 0 := by decide +kernel

theorem stL3_50_57_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 2 []) (qL3_50_57.getD 3 0) = qL3_50_57.getD 2 0 := by decide +kernel

theorem stL3_50_57_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 3 []) (qL3_50_57.getD 4 0) = qL3_50_57.getD 3 0 := by decide +kernel

theorem stL3_50_57_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 4 []) (qL3_50_57.getD 5 0) = qL3_50_57.getD 4 0 := by decide +kernel

theorem stL3_50_57_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 5 []) (qL3_50_57.getD 6 0) = qL3_50_57.getD 5 0 := by decide +kernel

theorem stL3_50_57_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 6 []) (qL3_50_57.getD 7 0) = qL3_50_57.getD 6 0 := by decide +kernel

theorem stL3_50_57_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 7 []) (qL3_50_57.getD 8 0) = qL3_50_57.getD 7 0 := by decide +kernel

theorem stL3_50_57_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 8 []) (qL3_50_57.getD 9 0) = qL3_50_57.getD 8 0 := by decide +kernel

theorem stL3_50_57_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 9 []) (qL3_50_57.getD 10 0) = qL3_50_57.getD 9 0 := by decide +kernel

theorem stL3_50_57_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 10 []) (qL3_50_57.getD 11 0) = qL3_50_57.getD 10 0 := by decide +kernel

theorem stL3_50_57_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 11 []) (qL3_50_57.getD 12 0) = qL3_50_57.getD 11 0 := by decide +kernel

theorem stL3_50_57_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 12 []) (qL3_50_57.getD 13 0) = qL3_50_57.getD 12 0 := by decide +kernel

theorem stL3_50_57_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 13 []) (qL3_50_57.getD 14 0) = qL3_50_57.getD 13 0 := by decide +kernel

theorem stL3_50_57_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 14 []) (qL3_50_57.getD 15 0) = qL3_50_57.getD 14 0 := by decide +kernel

theorem stL3_50_57_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 15 []) (qL3_50_57.getD 16 0) = qL3_50_57.getD 15 0 := by decide +kernel

theorem stR3_50_57_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_57.getD 0 []) (qR3_50_57.getD 1 0) = qR3_50_57.getD 0 0 := by decide +kernel

theorem stR3_50_57_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_57.getD 1 []) (qR3_50_57.getD 2 0) = qR3_50_57.getD 1 0 := by decide +kernel

theorem evL3_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_57 ++ LWL_50_57) 221549 = qL3_50_57.getD 0 0 := by
  have hlen : csL_50_57.length = 16 := by decide +kernel
  have hfl : csL_50_57.flatten = XZ_50_57 ++ LWL_50_57 := by decide +kernel
  have hq : qL3_50_57.getD 16 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_50_57 (fun k => qL3_50_57.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_50_57_0, stL3_50_57_1, stL3_50_57_2, stL3_50_57_3, stL3_50_57_4, stL3_50_57_5, stL3_50_57_6, stL3_50_57_7, stL3_50_57_8, stL3_50_57_9, stL3_50_57_10, stL3_50_57_11, stL3_50_57_12, stL3_50_57_13, stL3_50_57_14, stL3_50_57_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (G_50_57 ++ XZ_50_57) 221549 = qR3_50_57.getD 0 0 := by
  have hlen : csR_50_57.length = 2 := by decide +kernel
  have hfl : csR_50_57.flatten = G_50_57 ++ XZ_50_57 := by decide +kernel
  have hq : qR3_50_57.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_50_57 (fun k => qR3_50_57.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_50_57_0, stR3_50_57_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_57 ++ LWL_50_57) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_50_57 ++ XZ_50_57) 221549 := by
  rw [evL3_50_57, evR3_50_57]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
