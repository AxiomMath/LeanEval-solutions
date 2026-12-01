module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_73_79
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL4_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 0 []) (qL4_73_79.getD 1 0) = qL4_73_79.getD 0 0 := by decide +kernel

theorem stL4_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 1 []) (qL4_73_79.getD 2 0) = qL4_73_79.getD 1 0 := by decide +kernel

theorem stL4_73_79_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 2 []) (qL4_73_79.getD 3 0) = qL4_73_79.getD 2 0 := by decide +kernel

theorem stL4_73_79_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 3 []) (qL4_73_79.getD 4 0) = qL4_73_79.getD 3 0 := by decide +kernel

theorem stL4_73_79_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 4 []) (qL4_73_79.getD 5 0) = qL4_73_79.getD 4 0 := by decide +kernel

theorem stL4_73_79_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 5 []) (qL4_73_79.getD 6 0) = qL4_73_79.getD 5 0 := by decide +kernel

theorem stL4_73_79_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 6 []) (qL4_73_79.getD 7 0) = qL4_73_79.getD 6 0 := by decide +kernel

theorem stL4_73_79_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 7 []) (qL4_73_79.getD 8 0) = qL4_73_79.getD 7 0 := by decide +kernel

theorem stL4_73_79_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 8 []) (qL4_73_79.getD 9 0) = qL4_73_79.getD 8 0 := by decide +kernel

theorem stL4_73_79_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 9 []) (qL4_73_79.getD 10 0) = qL4_73_79.getD 9 0 := by decide +kernel

theorem stL4_73_79_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 10 []) (qL4_73_79.getD 11 0) = qL4_73_79.getD 10 0 := by decide +kernel

theorem stL4_73_79_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 11 []) (qL4_73_79.getD 12 0) = qL4_73_79.getD 11 0 := by decide +kernel

theorem stL4_73_79_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 12 []) (qL4_73_79.getD 13 0) = qL4_73_79.getD 12 0 := by decide +kernel

theorem stL4_73_79_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 13 []) (qL4_73_79.getD 14 0) = qL4_73_79.getD 13 0 := by decide +kernel

theorem stL4_73_79_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 14 []) (qL4_73_79.getD 15 0) = qL4_73_79.getD 14 0 := by decide +kernel

theorem stL4_73_79_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 15 []) (qL4_73_79.getD 16 0) = qL4_73_79.getD 15 0 := by decide +kernel

theorem stL4_73_79_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 16 []) (qL4_73_79.getD 17 0) = qL4_73_79.getD 16 0 := by decide +kernel

theorem stR4_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 0 []) (qR4_73_79.getD 1 0) = qR4_73_79.getD 0 0 := by decide +kernel

theorem stR4_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 1 []) (qR4_73_79.getD 2 0) = qR4_73_79.getD 1 0 := by decide +kernel

theorem evL4_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 266275 = qL4_73_79.getD 0 0 := by
  have hlen : csL_73_79.length = 17 := by decide +kernel
  have hfl : csL_73_79.flatten = XZ_73_79 ++ LWL_73_79 := by decide +kernel
  have hq : qL4_73_79.getD 17 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_73_79 (fun k => qL4_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_73_79_0, stL4_73_79_1, stL4_73_79_2, stL4_73_79_3, stL4_73_79_4, stL4_73_79_5, stL4_73_79_6, stL4_73_79_7, stL4_73_79_8, stL4_73_79_9, stL4_73_79_10, stL4_73_79_11, stL4_73_79_12, stL4_73_79_13, stL4_73_79_14, stL4_73_79_15, stL4_73_79_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 266275 = qR4_73_79.getD 0 0 := by
  have hlen : csR_73_79.length = 2 := by decide +kernel
  have hfl : csR_73_79.flatten = G_73_79 ++ XZ_73_79 := by decide +kernel
  have hq : qR4_73_79.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_73_79 (fun k => qR4_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_73_79_0, stR4_73_79_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 266275 := by
  rw [evL4_73_79, evR4_73_79]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
