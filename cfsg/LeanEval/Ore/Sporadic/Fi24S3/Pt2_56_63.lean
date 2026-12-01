module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_56_63
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL2_56_63_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 0 []) (qL2_56_63.getD 1 0) = qL2_56_63.getD 0 0 := by decide +kernel

theorem stL2_56_63_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 1 []) (qL2_56_63.getD 2 0) = qL2_56_63.getD 1 0 := by decide +kernel

theorem stL2_56_63_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 2 []) (qL2_56_63.getD 3 0) = qL2_56_63.getD 2 0 := by decide +kernel

theorem stL2_56_63_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 3 []) (qL2_56_63.getD 4 0) = qL2_56_63.getD 3 0 := by decide +kernel

theorem stL2_56_63_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 4 []) (qL2_56_63.getD 5 0) = qL2_56_63.getD 4 0 := by decide +kernel

theorem stL2_56_63_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 5 []) (qL2_56_63.getD 6 0) = qL2_56_63.getD 5 0 := by decide +kernel

theorem stL2_56_63_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 6 []) (qL2_56_63.getD 7 0) = qL2_56_63.getD 6 0 := by decide +kernel

theorem stL2_56_63_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 7 []) (qL2_56_63.getD 8 0) = qL2_56_63.getD 7 0 := by decide +kernel

theorem stL2_56_63_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 8 []) (qL2_56_63.getD 9 0) = qL2_56_63.getD 8 0 := by decide +kernel

theorem stL2_56_63_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 9 []) (qL2_56_63.getD 10 0) = qL2_56_63.getD 9 0 := by decide +kernel

theorem stL2_56_63_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 10 []) (qL2_56_63.getD 11 0) = qL2_56_63.getD 10 0 := by decide +kernel

theorem stL2_56_63_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 11 []) (qL2_56_63.getD 12 0) = qL2_56_63.getD 11 0 := by decide +kernel

theorem stL2_56_63_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 12 []) (qL2_56_63.getD 13 0) = qL2_56_63.getD 12 0 := by decide +kernel

theorem stL2_56_63_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 13 []) (qL2_56_63.getD 14 0) = qL2_56_63.getD 13 0 := by decide +kernel

theorem stL2_56_63_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_63.getD 14 []) (qL2_56_63.getD 15 0) = qL2_56_63.getD 14 0 := by decide +kernel

theorem stR2_56_63_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_63.getD 0 []) (qR2_56_63.getD 1 0) = qR2_56_63.getD 0 0 := by decide +kernel

theorem stR2_56_63_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_63.getD 1 []) (qR2_56_63.getD 2 0) = qR2_56_63.getD 1 0 := by decide +kernel

theorem evL2_56_63 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_63 ++ LWL_56_63) 5604 = qL2_56_63.getD 0 0 := by
  have hlen : csL_56_63.length = 15 := by decide +kernel
  have hfl : csL_56_63.flatten = XZ_56_63 ++ LWL_56_63 := by decide +kernel
  have hq : qL2_56_63.getD 15 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_56_63 (fun k => qL2_56_63.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_56_63_0, stL2_56_63_1, stL2_56_63_2, stL2_56_63_3, stL2_56_63_4, stL2_56_63_5, stL2_56_63_6, stL2_56_63_7, stL2_56_63_8, stL2_56_63_9, stL2_56_63_10, stL2_56_63_11, stL2_56_63_12, stL2_56_63_13, stL2_56_63_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_56_63 : apF (letN CFSG.KD.Fi24Net.NW) (G_56_63 ++ XZ_56_63) 5604 = qR2_56_63.getD 0 0 := by
  have hlen : csR_56_63.length = 2 := by decide +kernel
  have hfl : csR_56_63.flatten = G_56_63 ++ XZ_56_63 := by decide +kernel
  have hq : qR2_56_63.getD 2 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_56_63 (fun k => qR2_56_63.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_56_63_0, stR2_56_63_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_56_63 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_63 ++ LWL_56_63) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_56_63 ++ XZ_56_63) 5604 := by
  rw [evL2_56_63, evR2_56_63]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
