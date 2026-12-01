module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_72_77
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem stL5_72_77_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 0 []) (qL5_72_77.getD 1 0) = qL5_72_77.getD 0 0 := by decide +kernel

theorem stL5_72_77_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 1 []) (qL5_72_77.getD 2 0) = qL5_72_77.getD 1 0 := by decide +kernel

theorem stL5_72_77_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 2 []) (qL5_72_77.getD 3 0) = qL5_72_77.getD 2 0 := by decide +kernel

theorem stL5_72_77_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 3 []) (qL5_72_77.getD 4 0) = qL5_72_77.getD 3 0 := by decide +kernel

theorem stL5_72_77_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 4 []) (qL5_72_77.getD 5 0) = qL5_72_77.getD 4 0 := by decide +kernel

theorem stL5_72_77_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 5 []) (qL5_72_77.getD 6 0) = qL5_72_77.getD 5 0 := by decide +kernel

theorem stL5_72_77_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 6 []) (qL5_72_77.getD 7 0) = qL5_72_77.getD 6 0 := by decide +kernel

theorem stL5_72_77_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 7 []) (qL5_72_77.getD 8 0) = qL5_72_77.getD 7 0 := by decide +kernel

theorem stL5_72_77_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 8 []) (qL5_72_77.getD 9 0) = qL5_72_77.getD 8 0 := by decide +kernel

theorem stL5_72_77_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 9 []) (qL5_72_77.getD 10 0) = qL5_72_77.getD 9 0 := by decide +kernel

theorem stL5_72_77_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 10 []) (qL5_72_77.getD 11 0) = qL5_72_77.getD 10 0 := by decide +kernel

theorem stL5_72_77_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 11 []) (qL5_72_77.getD 12 0) = qL5_72_77.getD 11 0 := by decide +kernel

theorem stL5_72_77_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 12 []) (qL5_72_77.getD 13 0) = qL5_72_77.getD 12 0 := by decide +kernel

theorem stL5_72_77_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 13 []) (qL5_72_77.getD 14 0) = qL5_72_77.getD 13 0 := by decide +kernel

theorem stL5_72_77_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 14 []) (qL5_72_77.getD 15 0) = qL5_72_77.getD 14 0 := by decide +kernel

theorem stL5_72_77_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 15 []) (qL5_72_77.getD 16 0) = qL5_72_77.getD 15 0 := by decide +kernel

theorem stL5_72_77_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 16 []) (qL5_72_77.getD 17 0) = qL5_72_77.getD 16 0 := by decide +kernel

theorem stL5_72_77_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 17 []) (qL5_72_77.getD 18 0) = qL5_72_77.getD 17 0 := by decide +kernel

theorem stL5_72_77_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_77.getD 18 []) (qL5_72_77.getD 19 0) = qL5_72_77.getD 18 0 := by decide +kernel

theorem stR5_72_77_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_77.getD 0 []) (qR5_72_77.getD 1 0) = qR5_72_77.getD 0 0 := by decide +kernel

theorem stR5_72_77_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_77.getD 1 []) (qR5_72_77.getD 2 0) = qR5_72_77.getD 1 0 := by decide +kernel

theorem evL5_72_77 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_77 ++ LWL_72_77) 186844 = qL5_72_77.getD 0 0 := by
  have hlen : csL_72_77.length = 19 := by decide +kernel
  have hfl : csL_72_77.flatten = XZ_72_77 ++ LWL_72_77 := by decide +kernel
  have hq : qL5_72_77.getD 19 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_72_77 (fun k => qL5_72_77.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_72_77_0, stL5_72_77_1, stL5_72_77_2, stL5_72_77_3, stL5_72_77_4, stL5_72_77_5, stL5_72_77_6, stL5_72_77_7, stL5_72_77_8, stL5_72_77_9, stL5_72_77_10, stL5_72_77_11, stL5_72_77_12, stL5_72_77_13, stL5_72_77_14, stL5_72_77_15, stL5_72_77_16, stL5_72_77_17, stL5_72_77_18])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_72_77 : apF (letN CFSG.KD.Fi24Net.NW) (G_72_77 ++ XZ_72_77) 186844 = qR5_72_77.getD 0 0 := by
  have hlen : csR_72_77.length = 2 := by decide +kernel
  have hfl : csR_72_77.flatten = G_72_77 ++ XZ_72_77 := by decide +kernel
  have hq : qR5_72_77.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_72_77 (fun k => qR5_72_77.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_72_77_0, stR5_72_77_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_72_77 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_77 ++ LWL_72_77) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_72_77 ++ XZ_72_77) 186844 := by
  rw [evL5_72_77, evR5_72_77]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
