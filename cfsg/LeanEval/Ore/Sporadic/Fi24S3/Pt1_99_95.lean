module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_99_95
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL1_99_95_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 0 []) (qL1_99_95.getD 1 0) = qL1_99_95.getD 0 0 := by decide +kernel

theorem stL1_99_95_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 1 []) (qL1_99_95.getD 2 0) = qL1_99_95.getD 1 0 := by decide +kernel

theorem stL1_99_95_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 2 []) (qL1_99_95.getD 3 0) = qL1_99_95.getD 2 0 := by decide +kernel

theorem stL1_99_95_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 3 []) (qL1_99_95.getD 4 0) = qL1_99_95.getD 3 0 := by decide +kernel

theorem stL1_99_95_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 4 []) (qL1_99_95.getD 5 0) = qL1_99_95.getD 4 0 := by decide +kernel

theorem stL1_99_95_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 5 []) (qL1_99_95.getD 6 0) = qL1_99_95.getD 5 0 := by decide +kernel

theorem stL1_99_95_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 6 []) (qL1_99_95.getD 7 0) = qL1_99_95.getD 6 0 := by decide +kernel

theorem stL1_99_95_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 7 []) (qL1_99_95.getD 8 0) = qL1_99_95.getD 7 0 := by decide +kernel

theorem stL1_99_95_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 8 []) (qL1_99_95.getD 9 0) = qL1_99_95.getD 8 0 := by decide +kernel

theorem stL1_99_95_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 9 []) (qL1_99_95.getD 10 0) = qL1_99_95.getD 9 0 := by decide +kernel

theorem stL1_99_95_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_99_95.getD 10 []) (qL1_99_95.getD 11 0) = qL1_99_95.getD 10 0 := by decide +kernel

theorem stR1_99_95_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_99_95.getD 0 []) (qR1_99_95.getD 1 0) = qR1_99_95.getD 0 0 := by decide +kernel

theorem stR1_99_95_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_99_95.getD 1 []) (qR1_99_95.getD 2 0) = qR1_99_95.getD 1 0 := by decide +kernel

theorem evL1_99_95 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_99_95 ++ LWL_99_95) 305530 = qL1_99_95.getD 0 0 := by
  have hlen : csL_99_95.length = 11 := by decide +kernel
  have hfl : csL_99_95.flatten = XZ_99_95 ++ LWL_99_95 := by decide +kernel
  have hq : qL1_99_95.getD 11 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_99_95 (fun k => qL1_99_95.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_99_95_0, stL1_99_95_1, stL1_99_95_2, stL1_99_95_3, stL1_99_95_4, stL1_99_95_5, stL1_99_95_6, stL1_99_95_7, stL1_99_95_8, stL1_99_95_9, stL1_99_95_10])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_99_95 : apF (letN CFSG.KD.Fi24Net.NW) (G_99_95 ++ XZ_99_95) 305530 = qR1_99_95.getD 0 0 := by
  have hlen : csR_99_95.length = 2 := by decide +kernel
  have hfl : csR_99_95.flatten = G_99_95 ++ XZ_99_95 := by decide +kernel
  have hq : qR1_99_95.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_99_95 (fun k => qR1_99_95.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_99_95_0, stR1_99_95_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_99_95 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_99_95 ++ LWL_99_95) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_99_95 ++ XZ_99_95) 305530 := by
  rw [evL1_99_95, evR1_99_95]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
