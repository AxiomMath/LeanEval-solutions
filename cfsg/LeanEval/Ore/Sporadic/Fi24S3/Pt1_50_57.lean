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

theorem stL1_50_57_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 0 []) (qL1_50_57.getD 1 0) = qL1_50_57.getD 0 0 := by decide +kernel

theorem stL1_50_57_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 1 []) (qL1_50_57.getD 2 0) = qL1_50_57.getD 1 0 := by decide +kernel

theorem stL1_50_57_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 2 []) (qL1_50_57.getD 3 0) = qL1_50_57.getD 2 0 := by decide +kernel

theorem stL1_50_57_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 3 []) (qL1_50_57.getD 4 0) = qL1_50_57.getD 3 0 := by decide +kernel

theorem stL1_50_57_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 4 []) (qL1_50_57.getD 5 0) = qL1_50_57.getD 4 0 := by decide +kernel

theorem stL1_50_57_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 5 []) (qL1_50_57.getD 6 0) = qL1_50_57.getD 5 0 := by decide +kernel

theorem stL1_50_57_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 6 []) (qL1_50_57.getD 7 0) = qL1_50_57.getD 6 0 := by decide +kernel

theorem stL1_50_57_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 7 []) (qL1_50_57.getD 8 0) = qL1_50_57.getD 7 0 := by decide +kernel

theorem stL1_50_57_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 8 []) (qL1_50_57.getD 9 0) = qL1_50_57.getD 8 0 := by decide +kernel

theorem stL1_50_57_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 9 []) (qL1_50_57.getD 10 0) = qL1_50_57.getD 9 0 := by decide +kernel

theorem stL1_50_57_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 10 []) (qL1_50_57.getD 11 0) = qL1_50_57.getD 10 0 := by decide +kernel

theorem stL1_50_57_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 11 []) (qL1_50_57.getD 12 0) = qL1_50_57.getD 11 0 := by decide +kernel

theorem stL1_50_57_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 12 []) (qL1_50_57.getD 13 0) = qL1_50_57.getD 12 0 := by decide +kernel

theorem stL1_50_57_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 13 []) (qL1_50_57.getD 14 0) = qL1_50_57.getD 13 0 := by decide +kernel

theorem stL1_50_57_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 14 []) (qL1_50_57.getD 15 0) = qL1_50_57.getD 14 0 := by decide +kernel

theorem stL1_50_57_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_50_57.getD 15 []) (qL1_50_57.getD 16 0) = qL1_50_57.getD 15 0 := by decide +kernel

theorem stR1_50_57_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_57.getD 0 []) (qR1_50_57.getD 1 0) = qR1_50_57.getD 0 0 := by decide +kernel

theorem stR1_50_57_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_50_57.getD 1 []) (qR1_50_57.getD 2 0) = qR1_50_57.getD 1 0 := by decide +kernel

theorem evL1_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_57 ++ LWL_50_57) 305530 = qL1_50_57.getD 0 0 := by
  have hlen : csL_50_57.length = 16 := by decide +kernel
  have hfl : csL_50_57.flatten = XZ_50_57 ++ LWL_50_57 := by decide +kernel
  have hq : qL1_50_57.getD 16 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_50_57 (fun k => qL1_50_57.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_50_57_0, stL1_50_57_1, stL1_50_57_2, stL1_50_57_3, stL1_50_57_4, stL1_50_57_5, stL1_50_57_6, stL1_50_57_7, stL1_50_57_8, stL1_50_57_9, stL1_50_57_10, stL1_50_57_11, stL1_50_57_12, stL1_50_57_13, stL1_50_57_14, stL1_50_57_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (G_50_57 ++ XZ_50_57) 305530 = qR1_50_57.getD 0 0 := by
  have hlen : csR_50_57.length = 2 := by decide +kernel
  have hfl : csR_50_57.flatten = G_50_57 ++ XZ_50_57 := by decide +kernel
  have hq : qR1_50_57.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_50_57 (fun k => qR1_50_57.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_50_57_0, stR1_50_57_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_50_57 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_50_57 ++ LWL_50_57) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_50_57 ++ XZ_50_57) 305530 := by
  rw [evL1_50_57, evR1_50_57]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
