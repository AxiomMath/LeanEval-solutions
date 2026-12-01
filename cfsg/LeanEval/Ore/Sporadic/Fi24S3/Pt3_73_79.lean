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

theorem stL3_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 0 []) (qL3_73_79.getD 1 0) = qL3_73_79.getD 0 0 := by decide +kernel

theorem stL3_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 1 []) (qL3_73_79.getD 2 0) = qL3_73_79.getD 1 0 := by decide +kernel

theorem stL3_73_79_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 2 []) (qL3_73_79.getD 3 0) = qL3_73_79.getD 2 0 := by decide +kernel

theorem stL3_73_79_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 3 []) (qL3_73_79.getD 4 0) = qL3_73_79.getD 3 0 := by decide +kernel

theorem stL3_73_79_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 4 []) (qL3_73_79.getD 5 0) = qL3_73_79.getD 4 0 := by decide +kernel

theorem stL3_73_79_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 5 []) (qL3_73_79.getD 6 0) = qL3_73_79.getD 5 0 := by decide +kernel

theorem stL3_73_79_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 6 []) (qL3_73_79.getD 7 0) = qL3_73_79.getD 6 0 := by decide +kernel

theorem stL3_73_79_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 7 []) (qL3_73_79.getD 8 0) = qL3_73_79.getD 7 0 := by decide +kernel

theorem stL3_73_79_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 8 []) (qL3_73_79.getD 9 0) = qL3_73_79.getD 8 0 := by decide +kernel

theorem stL3_73_79_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 9 []) (qL3_73_79.getD 10 0) = qL3_73_79.getD 9 0 := by decide +kernel

theorem stL3_73_79_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 10 []) (qL3_73_79.getD 11 0) = qL3_73_79.getD 10 0 := by decide +kernel

theorem stL3_73_79_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 11 []) (qL3_73_79.getD 12 0) = qL3_73_79.getD 11 0 := by decide +kernel

theorem stL3_73_79_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 12 []) (qL3_73_79.getD 13 0) = qL3_73_79.getD 12 0 := by decide +kernel

theorem stL3_73_79_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 13 []) (qL3_73_79.getD 14 0) = qL3_73_79.getD 13 0 := by decide +kernel

theorem stL3_73_79_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 14 []) (qL3_73_79.getD 15 0) = qL3_73_79.getD 14 0 := by decide +kernel

theorem stL3_73_79_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 15 []) (qL3_73_79.getD 16 0) = qL3_73_79.getD 15 0 := by decide +kernel

theorem stL3_73_79_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_73_79.getD 16 []) (qL3_73_79.getD 17 0) = qL3_73_79.getD 16 0 := by decide +kernel

theorem stR3_73_79_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 0 []) (qR3_73_79.getD 1 0) = qR3_73_79.getD 0 0 := by decide +kernel

theorem stR3_73_79_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_73_79.getD 1 []) (qR3_73_79.getD 2 0) = qR3_73_79.getD 1 0 := by decide +kernel

theorem evL3_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 221549 = qL3_73_79.getD 0 0 := by
  have hlen : csL_73_79.length = 17 := by decide +kernel
  have hfl : csL_73_79.flatten = XZ_73_79 ++ LWL_73_79 := by decide +kernel
  have hq : qL3_73_79.getD 17 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_73_79 (fun k => qL3_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_73_79_0, stL3_73_79_1, stL3_73_79_2, stL3_73_79_3, stL3_73_79_4, stL3_73_79_5, stL3_73_79_6, stL3_73_79_7, stL3_73_79_8, stL3_73_79_9, stL3_73_79_10, stL3_73_79_11, stL3_73_79_12, stL3_73_79_13, stL3_73_79_14, stL3_73_79_15, stL3_73_79_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 221549 = qR3_73_79.getD 0 0 := by
  have hlen : csR_73_79.length = 2 := by decide +kernel
  have hfl : csR_73_79.flatten = G_73_79 ++ XZ_73_79 := by decide +kernel
  have hq : qR3_73_79.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_73_79 (fun k => qR3_73_79.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_73_79_0, stR3_73_79_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_73_79 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_73_79 ++ LWL_73_79) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_73_79 ++ XZ_73_79) 221549 := by
  rw [evL3_73_79, evR3_73_79]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
