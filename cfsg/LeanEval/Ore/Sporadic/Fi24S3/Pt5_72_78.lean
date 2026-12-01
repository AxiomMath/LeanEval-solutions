module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_72_78
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL5_72_78_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 0 []) (qL5_72_78.getD 1 0) = qL5_72_78.getD 0 0 := by decide +kernel

theorem stL5_72_78_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 1 []) (qL5_72_78.getD 2 0) = qL5_72_78.getD 1 0 := by decide +kernel

theorem stL5_72_78_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 2 []) (qL5_72_78.getD 3 0) = qL5_72_78.getD 2 0 := by decide +kernel

theorem stL5_72_78_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 3 []) (qL5_72_78.getD 4 0) = qL5_72_78.getD 3 0 := by decide +kernel

theorem stL5_72_78_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 4 []) (qL5_72_78.getD 5 0) = qL5_72_78.getD 4 0 := by decide +kernel

theorem stL5_72_78_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 5 []) (qL5_72_78.getD 6 0) = qL5_72_78.getD 5 0 := by decide +kernel

theorem stL5_72_78_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 6 []) (qL5_72_78.getD 7 0) = qL5_72_78.getD 6 0 := by decide +kernel

theorem stL5_72_78_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 7 []) (qL5_72_78.getD 8 0) = qL5_72_78.getD 7 0 := by decide +kernel

theorem stL5_72_78_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 8 []) (qL5_72_78.getD 9 0) = qL5_72_78.getD 8 0 := by decide +kernel

theorem stL5_72_78_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 9 []) (qL5_72_78.getD 10 0) = qL5_72_78.getD 9 0 := by decide +kernel

theorem stL5_72_78_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 10 []) (qL5_72_78.getD 11 0) = qL5_72_78.getD 10 0 := by decide +kernel

theorem stL5_72_78_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 11 []) (qL5_72_78.getD 12 0) = qL5_72_78.getD 11 0 := by decide +kernel

theorem stL5_72_78_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 12 []) (qL5_72_78.getD 13 0) = qL5_72_78.getD 12 0 := by decide +kernel

theorem stL5_72_78_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 13 []) (qL5_72_78.getD 14 0) = qL5_72_78.getD 13 0 := by decide +kernel

theorem stL5_72_78_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 14 []) (qL5_72_78.getD 15 0) = qL5_72_78.getD 14 0 := by decide +kernel

theorem stL5_72_78_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_78.getD 15 []) (qL5_72_78.getD 16 0) = qL5_72_78.getD 15 0 := by decide +kernel

theorem stR5_72_78_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_78.getD 0 []) (qR5_72_78.getD 1 0) = qR5_72_78.getD 0 0 := by decide +kernel

theorem stR5_72_78_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_78.getD 1 []) (qR5_72_78.getD 2 0) = qR5_72_78.getD 1 0 := by decide +kernel

theorem evL5_72_78 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_78 ++ LWL_72_78) 186844 = qL5_72_78.getD 0 0 := by
  have hlen : csL_72_78.length = 16 := by decide +kernel
  have hfl : csL_72_78.flatten = XZ_72_78 ++ LWL_72_78 := by decide +kernel
  have hq : qL5_72_78.getD 16 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_72_78 (fun k => qL5_72_78.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_72_78_0, stL5_72_78_1, stL5_72_78_2, stL5_72_78_3, stL5_72_78_4, stL5_72_78_5, stL5_72_78_6, stL5_72_78_7, stL5_72_78_8, stL5_72_78_9, stL5_72_78_10, stL5_72_78_11, stL5_72_78_12, stL5_72_78_13, stL5_72_78_14, stL5_72_78_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_72_78 : apF (letN CFSG.KD.Fi24Net.NW) (G_72_78 ++ XZ_72_78) 186844 = qR5_72_78.getD 0 0 := by
  have hlen : csR_72_78.length = 2 := by decide +kernel
  have hfl : csR_72_78.flatten = G_72_78 ++ XZ_72_78 := by decide +kernel
  have hq : qR5_72_78.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_72_78 (fun k => qR5_72_78.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_72_78_0, stR5_72_78_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_72_78 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_78 ++ LWL_72_78) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_72_78 ++ XZ_72_78) 186844 := by
  rw [evL5_72_78, evR5_72_78]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
