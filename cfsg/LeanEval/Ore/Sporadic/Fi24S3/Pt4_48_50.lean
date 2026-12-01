module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_48_50
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_48_50_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 0 []) (qL4_48_50.getD 1 0) = qL4_48_50.getD 0 0 := by decide +kernel

theorem stL4_48_50_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 1 []) (qL4_48_50.getD 2 0) = qL4_48_50.getD 1 0 := by decide +kernel

theorem stL4_48_50_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 2 []) (qL4_48_50.getD 3 0) = qL4_48_50.getD 2 0 := by decide +kernel

theorem stL4_48_50_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 3 []) (qL4_48_50.getD 4 0) = qL4_48_50.getD 3 0 := by decide +kernel

theorem stL4_48_50_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 4 []) (qL4_48_50.getD 5 0) = qL4_48_50.getD 4 0 := by decide +kernel

theorem stL4_48_50_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 5 []) (qL4_48_50.getD 6 0) = qL4_48_50.getD 5 0 := by decide +kernel

theorem stL4_48_50_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 6 []) (qL4_48_50.getD 7 0) = qL4_48_50.getD 6 0 := by decide +kernel

theorem stL4_48_50_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 7 []) (qL4_48_50.getD 8 0) = qL4_48_50.getD 7 0 := by decide +kernel

theorem stL4_48_50_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 8 []) (qL4_48_50.getD 9 0) = qL4_48_50.getD 8 0 := by decide +kernel

theorem stL4_48_50_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 9 []) (qL4_48_50.getD 10 0) = qL4_48_50.getD 9 0 := by decide +kernel

theorem stL4_48_50_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 10 []) (qL4_48_50.getD 11 0) = qL4_48_50.getD 10 0 := by decide +kernel

theorem stL4_48_50_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 11 []) (qL4_48_50.getD 12 0) = qL4_48_50.getD 11 0 := by decide +kernel

theorem stL4_48_50_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 12 []) (qL4_48_50.getD 13 0) = qL4_48_50.getD 12 0 := by decide +kernel

theorem stL4_48_50_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 13 []) (qL4_48_50.getD 14 0) = qL4_48_50.getD 13 0 := by decide +kernel

theorem stL4_48_50_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 14 []) (qL4_48_50.getD 15 0) = qL4_48_50.getD 14 0 := by decide +kernel

theorem stL4_48_50_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 15 []) (qL4_48_50.getD 16 0) = qL4_48_50.getD 15 0 := by decide +kernel

theorem stL4_48_50_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_48_50.getD 16 []) (qL4_48_50.getD 17 0) = qL4_48_50.getD 16 0 := by decide +kernel

theorem stR4_48_50_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_48_50.getD 0 []) (qR4_48_50.getD 1 0) = qR4_48_50.getD 0 0 := by decide +kernel

theorem stR4_48_50_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_48_50.getD 1 []) (qR4_48_50.getD 2 0) = qR4_48_50.getD 1 0 := by decide +kernel

theorem evL4_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_48_50 ++ LWL_48_50) 266275 = qL4_48_50.getD 0 0 := by
  have hlen : csL_48_50.length = 17 := by decide +kernel
  have hfl : csL_48_50.flatten = XZ_48_50 ++ LWL_48_50 := by decide +kernel
  have hq : qL4_48_50.getD 17 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_48_50 (fun k => qL4_48_50.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_48_50_0, stL4_48_50_1, stL4_48_50_2, stL4_48_50_3, stL4_48_50_4, stL4_48_50_5, stL4_48_50_6, stL4_48_50_7, stL4_48_50_8, stL4_48_50_9, stL4_48_50_10, stL4_48_50_11, stL4_48_50_12, stL4_48_50_13, stL4_48_50_14, stL4_48_50_15, stL4_48_50_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (G_48_50 ++ XZ_48_50) 266275 = qR4_48_50.getD 0 0 := by
  have hlen : csR_48_50.length = 2 := by decide +kernel
  have hfl : csR_48_50.flatten = G_48_50 ++ XZ_48_50 := by decide +kernel
  have hq : qR4_48_50.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_48_50 (fun k => qR4_48_50.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_48_50_0, stR4_48_50_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_48_50 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_48_50 ++ LWL_48_50) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_48_50 ++ XZ_48_50) 266275 := by
  rw [evL4_48_50, evR4_48_50]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
