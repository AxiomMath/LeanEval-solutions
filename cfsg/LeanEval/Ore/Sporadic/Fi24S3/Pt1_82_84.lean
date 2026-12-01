module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_82_84
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL1_82_84_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 0 []) (qL1_82_84.getD 1 0) = qL1_82_84.getD 0 0 := by decide +kernel

theorem stL1_82_84_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 1 []) (qL1_82_84.getD 2 0) = qL1_82_84.getD 1 0 := by decide +kernel

theorem stL1_82_84_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 2 []) (qL1_82_84.getD 3 0) = qL1_82_84.getD 2 0 := by decide +kernel

theorem stL1_82_84_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 3 []) (qL1_82_84.getD 4 0) = qL1_82_84.getD 3 0 := by decide +kernel

theorem stL1_82_84_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 4 []) (qL1_82_84.getD 5 0) = qL1_82_84.getD 4 0 := by decide +kernel

theorem stL1_82_84_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 5 []) (qL1_82_84.getD 6 0) = qL1_82_84.getD 5 0 := by decide +kernel

theorem stL1_82_84_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_82_84.getD 6 []) (qL1_82_84.getD 7 0) = qL1_82_84.getD 6 0 := by decide +kernel

theorem stR1_82_84_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_82_84.getD 0 []) (qR1_82_84.getD 1 0) = qR1_82_84.getD 0 0 := by decide +kernel

theorem stR1_82_84_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_82_84.getD 1 []) (qR1_82_84.getD 2 0) = qR1_82_84.getD 1 0 := by decide +kernel

theorem evL1_82_84 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_82_84 ++ LWL_82_84) 305530 = qL1_82_84.getD 0 0 := by
  have hlen : csL_82_84.length = 7 := by decide +kernel
  have hfl : csL_82_84.flatten = XZ_82_84 ++ LWL_82_84 := by decide +kernel
  have hq : qL1_82_84.getD 7 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_82_84 (fun k => qL1_82_84.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_82_84_0, stL1_82_84_1, stL1_82_84_2, stL1_82_84_3, stL1_82_84_4, stL1_82_84_5, stL1_82_84_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_82_84 : apF (letN CFSG.KD.Fi24Net.NW) (G_82_84 ++ XZ_82_84) 305530 = qR1_82_84.getD 0 0 := by
  have hlen : csR_82_84.length = 2 := by decide +kernel
  have hfl : csR_82_84.flatten = G_82_84 ++ XZ_82_84 := by decide +kernel
  have hq : qR1_82_84.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_82_84 (fun k => qR1_82_84.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_82_84_0, stR1_82_84_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_82_84 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_82_84 ++ LWL_82_84) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_82_84 ++ XZ_82_84) 305530 := by
  rw [evL1_82_84, evR1_82_84]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
