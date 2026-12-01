module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_56_62
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL1_56_62_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 0 []) (qL1_56_62.getD 1 0) = qL1_56_62.getD 0 0 := by decide +kernel

theorem stL1_56_62_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 1 []) (qL1_56_62.getD 2 0) = qL1_56_62.getD 1 0 := by decide +kernel

theorem stL1_56_62_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 2 []) (qL1_56_62.getD 3 0) = qL1_56_62.getD 2 0 := by decide +kernel

theorem stL1_56_62_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 3 []) (qL1_56_62.getD 4 0) = qL1_56_62.getD 3 0 := by decide +kernel

theorem stL1_56_62_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 4 []) (qL1_56_62.getD 5 0) = qL1_56_62.getD 4 0 := by decide +kernel

theorem stL1_56_62_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 5 []) (qL1_56_62.getD 6 0) = qL1_56_62.getD 5 0 := by decide +kernel

theorem stL1_56_62_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 6 []) (qL1_56_62.getD 7 0) = qL1_56_62.getD 6 0 := by decide +kernel

theorem stL1_56_62_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 7 []) (qL1_56_62.getD 8 0) = qL1_56_62.getD 7 0 := by decide +kernel

theorem stL1_56_62_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 8 []) (qL1_56_62.getD 9 0) = qL1_56_62.getD 8 0 := by decide +kernel

theorem stL1_56_62_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 9 []) (qL1_56_62.getD 10 0) = qL1_56_62.getD 9 0 := by decide +kernel

theorem stL1_56_62_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 10 []) (qL1_56_62.getD 11 0) = qL1_56_62.getD 10 0 := by decide +kernel

theorem stL1_56_62_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 11 []) (qL1_56_62.getD 12 0) = qL1_56_62.getD 11 0 := by decide +kernel

theorem stR1_56_62_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_62.getD 0 []) (qR1_56_62.getD 1 0) = qR1_56_62.getD 0 0 := by decide +kernel

theorem stR1_56_62_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_62.getD 1 []) (qR1_56_62.getD 2 0) = qR1_56_62.getD 1 0 := by decide +kernel

theorem evL1_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_62 ++ LWL_56_62) 305530 = qL1_56_62.getD 0 0 := by
  have hlen : csL_56_62.length = 12 := by decide +kernel
  have hfl : csL_56_62.flatten = XZ_56_62 ++ LWL_56_62 := by decide +kernel
  have hq : qL1_56_62.getD 12 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_56_62 (fun k => qL1_56_62.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_56_62_0, stL1_56_62_1, stL1_56_62_2, stL1_56_62_3, stL1_56_62_4, stL1_56_62_5, stL1_56_62_6, stL1_56_62_7, stL1_56_62_8, stL1_56_62_9, stL1_56_62_10, stL1_56_62_11])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (G_56_62 ++ XZ_56_62) 305530 = qR1_56_62.getD 0 0 := by
  have hlen : csR_56_62.length = 2 := by decide +kernel
  have hfl : csR_56_62.flatten = G_56_62 ++ XZ_56_62 := by decide +kernel
  have hq : qR1_56_62.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_56_62 (fun k => qR1_56_62.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_56_62_0, stR1_56_62_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_62 ++ LWL_56_62) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_56_62 ++ XZ_56_62) 305530 := by
  rw [evL1_56_62, evR1_56_62]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
