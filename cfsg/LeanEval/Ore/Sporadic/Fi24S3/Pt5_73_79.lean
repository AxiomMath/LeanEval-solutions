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

theorem stL5_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 0 []) (qL5_73_79.getD 1 0) = qL5_73_79.getD 0 0 := by decide +kernel

theorem stL5_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 1 []) (qL5_73_79.getD 2 0) = qL5_73_79.getD 1 0 := by decide +kernel

theorem stL5_73_79_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 2 []) (qL5_73_79.getD 3 0) = qL5_73_79.getD 2 0 := by decide +kernel

theorem stL5_73_79_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 3 []) (qL5_73_79.getD 4 0) = qL5_73_79.getD 3 0 := by decide +kernel

theorem stL5_73_79_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 4 []) (qL5_73_79.getD 5 0) = qL5_73_79.getD 4 0 := by decide +kernel

theorem stL5_73_79_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 5 []) (qL5_73_79.getD 6 0) = qL5_73_79.getD 5 0 := by decide +kernel

theorem stL5_73_79_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 6 []) (qL5_73_79.getD 7 0) = qL5_73_79.getD 6 0 := by decide +kernel

theorem stL5_73_79_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 7 []) (qL5_73_79.getD 8 0) = qL5_73_79.getD 7 0 := by decide +kernel

theorem stL5_73_79_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 8 []) (qL5_73_79.getD 9 0) = qL5_73_79.getD 8 0 := by decide +kernel

theorem stL5_73_79_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 9 []) (qL5_73_79.getD 10 0) = qL5_73_79.getD 9 0 := by decide +kernel

theorem stL5_73_79_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 10 []) (qL5_73_79.getD 11 0) = qL5_73_79.getD 10 0 := by decide +kernel

theorem stL5_73_79_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 11 []) (qL5_73_79.getD 12 0) = qL5_73_79.getD 11 0 := by decide +kernel

theorem stL5_73_79_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 12 []) (qL5_73_79.getD 13 0) = qL5_73_79.getD 12 0 := by decide +kernel

theorem stL5_73_79_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 13 []) (qL5_73_79.getD 14 0) = qL5_73_79.getD 13 0 := by decide +kernel

theorem stL5_73_79_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 14 []) (qL5_73_79.getD 15 0) = qL5_73_79.getD 14 0 := by decide +kernel

theorem stL5_73_79_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 15 []) (qL5_73_79.getD 16 0) = qL5_73_79.getD 15 0 := by decide +kernel

theorem stL5_73_79_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 16 []) (qL5_73_79.getD 17 0) = qL5_73_79.getD 16 0 := by decide +kernel

theorem stR5_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 0 []) (qR5_73_79.getD 1 0) = qR5_73_79.getD 0 0 := by decide +kernel

theorem stR5_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 1 []) (qR5_73_79.getD 2 0) = qR5_73_79.getD 1 0 := by decide +kernel

theorem evL5_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 186844 = qL5_73_79.getD 0 0 := by
  have hlen : csL_73_79.length = 17 := by decide +kernel
  have hfl : csL_73_79.flatten = XZ_73_79 ++ LWL_73_79 := by decide +kernel
  have hq : qL5_73_79.getD 17 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_73_79 (fun k => qL5_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_73_79_0, stL5_73_79_1, stL5_73_79_2, stL5_73_79_3, stL5_73_79_4, stL5_73_79_5, stL5_73_79_6, stL5_73_79_7, stL5_73_79_8, stL5_73_79_9, stL5_73_79_10, stL5_73_79_11, stL5_73_79_12, stL5_73_79_13, stL5_73_79_14, stL5_73_79_15, stL5_73_79_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 186844 = qR5_73_79.getD 0 0 := by
  have hlen : csR_73_79.length = 2 := by decide +kernel
  have hfl : csR_73_79.flatten = G_73_79 ++ XZ_73_79 := by decide +kernel
  have hq : qR5_73_79.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_73_79 (fun k => qR5_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_73_79_0, stR5_73_79_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 186844 := by
  rw [evL5_73_79, evR5_73_79]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
