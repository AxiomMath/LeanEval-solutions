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

theorem stL4_56_62_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 0 []) (qL4_56_62.getD 1 0) = qL4_56_62.getD 0 0 := by decide +kernel

theorem stL4_56_62_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 1 []) (qL4_56_62.getD 2 0) = qL4_56_62.getD 1 0 := by decide +kernel

theorem stL4_56_62_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 2 []) (qL4_56_62.getD 3 0) = qL4_56_62.getD 2 0 := by decide +kernel

theorem stL4_56_62_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 3 []) (qL4_56_62.getD 4 0) = qL4_56_62.getD 3 0 := by decide +kernel

theorem stL4_56_62_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 4 []) (qL4_56_62.getD 5 0) = qL4_56_62.getD 4 0 := by decide +kernel

theorem stL4_56_62_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 5 []) (qL4_56_62.getD 6 0) = qL4_56_62.getD 5 0 := by decide +kernel

theorem stL4_56_62_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 6 []) (qL4_56_62.getD 7 0) = qL4_56_62.getD 6 0 := by decide +kernel

theorem stL4_56_62_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 7 []) (qL4_56_62.getD 8 0) = qL4_56_62.getD 7 0 := by decide +kernel

theorem stL4_56_62_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 8 []) (qL4_56_62.getD 9 0) = qL4_56_62.getD 8 0 := by decide +kernel

theorem stL4_56_62_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 9 []) (qL4_56_62.getD 10 0) = qL4_56_62.getD 9 0 := by decide +kernel

theorem stL4_56_62_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 10 []) (qL4_56_62.getD 11 0) = qL4_56_62.getD 10 0 := by decide +kernel

theorem stL4_56_62_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_56_62.getD 11 []) (qL4_56_62.getD 12 0) = qL4_56_62.getD 11 0 := by decide +kernel

theorem stR4_56_62_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_62.getD 0 []) (qR4_56_62.getD 1 0) = qR4_56_62.getD 0 0 := by decide +kernel

theorem stR4_56_62_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_56_62.getD 1 []) (qR4_56_62.getD 2 0) = qR4_56_62.getD 1 0 := by decide +kernel

theorem evL4_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_62 ++ LWL_56_62) 266275 = qL4_56_62.getD 0 0 := by
  have hlen : csL_56_62.length = 12 := by decide +kernel
  have hfl : csL_56_62.flatten = XZ_56_62 ++ LWL_56_62 := by decide +kernel
  have hq : qL4_56_62.getD 12 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_56_62 (fun k => qL4_56_62.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_56_62_0, stL4_56_62_1, stL4_56_62_2, stL4_56_62_3, stL4_56_62_4, stL4_56_62_5, stL4_56_62_6, stL4_56_62_7, stL4_56_62_8, stL4_56_62_9, stL4_56_62_10, stL4_56_62_11])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (G_56_62 ++ XZ_56_62) 266275 = qR4_56_62.getD 0 0 := by
  have hlen : csR_56_62.length = 2 := by decide +kernel
  have hfl : csR_56_62.flatten = G_56_62 ++ XZ_56_62 := by decide +kernel
  have hq : qR4_56_62.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_56_62 (fun k => qR4_56_62.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_56_62_0, stR4_56_62_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_56_62 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_56_62 ++ LWL_56_62) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_56_62 ++ XZ_56_62) 266275 := by
  rw [evL4_56_62, evR4_56_62]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
