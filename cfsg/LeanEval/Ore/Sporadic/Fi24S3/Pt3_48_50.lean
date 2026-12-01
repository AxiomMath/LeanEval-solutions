module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_48_50
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_48_50_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 0 []) (qL3_48_50.getD 1 0) = qL3_48_50.getD 0 0 := by decide +kernel

theorem stL3_48_50_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 1 []) (qL3_48_50.getD 2 0) = qL3_48_50.getD 1 0 := by decide +kernel

theorem stL3_48_50_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 2 []) (qL3_48_50.getD 3 0) = qL3_48_50.getD 2 0 := by decide +kernel

theorem stL3_48_50_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 3 []) (qL3_48_50.getD 4 0) = qL3_48_50.getD 3 0 := by decide +kernel

theorem stL3_48_50_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 4 []) (qL3_48_50.getD 5 0) = qL3_48_50.getD 4 0 := by decide +kernel

theorem stL3_48_50_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 5 []) (qL3_48_50.getD 6 0) = qL3_48_50.getD 5 0 := by decide +kernel

theorem stL3_48_50_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 6 []) (qL3_48_50.getD 7 0) = qL3_48_50.getD 6 0 := by decide +kernel

theorem stL3_48_50_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 7 []) (qL3_48_50.getD 8 0) = qL3_48_50.getD 7 0 := by decide +kernel

theorem stL3_48_50_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 8 []) (qL3_48_50.getD 9 0) = qL3_48_50.getD 8 0 := by decide +kernel

theorem stL3_48_50_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 9 []) (qL3_48_50.getD 10 0) = qL3_48_50.getD 9 0 := by decide +kernel

theorem stL3_48_50_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 10 []) (qL3_48_50.getD 11 0) = qL3_48_50.getD 10 0 := by decide +kernel

theorem stL3_48_50_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 11 []) (qL3_48_50.getD 12 0) = qL3_48_50.getD 11 0 := by decide +kernel

theorem stL3_48_50_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 12 []) (qL3_48_50.getD 13 0) = qL3_48_50.getD 12 0 := by decide +kernel

theorem stL3_48_50_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 13 []) (qL3_48_50.getD 14 0) = qL3_48_50.getD 13 0 := by decide +kernel

theorem stL3_48_50_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 14 []) (qL3_48_50.getD 15 0) = qL3_48_50.getD 14 0 := by decide +kernel

theorem stL3_48_50_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 15 []) (qL3_48_50.getD 16 0) = qL3_48_50.getD 15 0 := by decide +kernel

theorem stL3_48_50_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 16 []) (qL3_48_50.getD 17 0) = qL3_48_50.getD 16 0 := by decide +kernel

theorem stR3_48_50_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_48_50.getD 0 []) (qR3_48_50.getD 1 0) = qR3_48_50.getD 0 0 := by decide +kernel

theorem stR3_48_50_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_48_50.getD 1 []) (qR3_48_50.getD 2 0) = qR3_48_50.getD 1 0 := by decide +kernel

theorem evL3_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_48_50 ++ LWL_48_50) 221549 = qL3_48_50.getD 0 0 := by
  have hlen : csL_48_50.length = 17 := by decide +kernel
  have hfl : csL_48_50.flatten = XZ_48_50 ++ LWL_48_50 := by decide +kernel
  have hq : qL3_48_50.getD 17 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_48_50 (fun k => qL3_48_50.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_48_50_0, stL3_48_50_1, stL3_48_50_2, stL3_48_50_3, stL3_48_50_4, stL3_48_50_5, stL3_48_50_6, stL3_48_50_7, stL3_48_50_8, stL3_48_50_9, stL3_48_50_10, stL3_48_50_11, stL3_48_50_12, stL3_48_50_13, stL3_48_50_14, stL3_48_50_15, stL3_48_50_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (G_48_50 ++ XZ_48_50) 221549 = qR3_48_50.getD 0 0 := by
  have hlen : csR_48_50.length = 2 := by decide +kernel
  have hfl : csR_48_50.flatten = G_48_50 ++ XZ_48_50 := by decide +kernel
  have hq : qR3_48_50.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_48_50 (fun k => qR3_48_50.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_48_50_0, stR3_48_50_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_48_50 ++ LWL_48_50) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_48_50 ++ XZ_48_50) 221549 := by
  rw [evL3_48_50, evR3_48_50]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
