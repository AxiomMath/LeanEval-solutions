module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_40_49
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_40_49_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 0 []) (qL4_40_49.getD 1 0) = qL4_40_49.getD 0 0 := by decide +kernel

theorem stL4_40_49_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 1 []) (qL4_40_49.getD 2 0) = qL4_40_49.getD 1 0 := by decide +kernel

theorem stL4_40_49_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 2 []) (qL4_40_49.getD 3 0) = qL4_40_49.getD 2 0 := by decide +kernel

theorem stL4_40_49_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 3 []) (qL4_40_49.getD 4 0) = qL4_40_49.getD 3 0 := by decide +kernel

theorem stL4_40_49_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 4 []) (qL4_40_49.getD 5 0) = qL4_40_49.getD 4 0 := by decide +kernel

theorem stL4_40_49_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 5 []) (qL4_40_49.getD 6 0) = qL4_40_49.getD 5 0 := by decide +kernel

theorem stL4_40_49_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 6 []) (qL4_40_49.getD 7 0) = qL4_40_49.getD 6 0 := by decide +kernel

theorem stL4_40_49_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 7 []) (qL4_40_49.getD 8 0) = qL4_40_49.getD 7 0 := by decide +kernel

theorem stL4_40_49_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 8 []) (qL4_40_49.getD 9 0) = qL4_40_49.getD 8 0 := by decide +kernel

theorem stL4_40_49_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 9 []) (qL4_40_49.getD 10 0) = qL4_40_49.getD 9 0 := by decide +kernel

theorem stL4_40_49_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 10 []) (qL4_40_49.getD 11 0) = qL4_40_49.getD 10 0 := by decide +kernel

theorem stL4_40_49_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 11 []) (qL4_40_49.getD 12 0) = qL4_40_49.getD 11 0 := by decide +kernel

theorem stL4_40_49_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 12 []) (qL4_40_49.getD 13 0) = qL4_40_49.getD 12 0 := by decide +kernel

theorem stL4_40_49_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 13 []) (qL4_40_49.getD 14 0) = qL4_40_49.getD 13 0 := by decide +kernel

theorem stL4_40_49_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 14 []) (qL4_40_49.getD 15 0) = qL4_40_49.getD 14 0 := by decide +kernel

theorem stL4_40_49_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 15 []) (qL4_40_49.getD 16 0) = qL4_40_49.getD 15 0 := by decide +kernel

theorem stR4_40_49_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 0 []) (qR4_40_49.getD 1 0) = qR4_40_49.getD 0 0 := by decide +kernel

theorem stR4_40_49_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 1 []) (qR4_40_49.getD 2 0) = qR4_40_49.getD 1 0 := by decide +kernel

theorem stR4_40_49_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 2 []) (qR4_40_49.getD 3 0) = qR4_40_49.getD 2 0 := by decide +kernel

theorem evL4_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_40_49 ++ LWL_40_49) 266275 = qL4_40_49.getD 0 0 := by
  have hlen : csL_40_49.length = 16 := by decide +kernel
  have hfl : csL_40_49.flatten = XZ_40_49 ++ LWL_40_49 := by decide +kernel
  have hq : qL4_40_49.getD 16 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_40_49 (fun k => qL4_40_49.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_40_49_0, stL4_40_49_1, stL4_40_49_2, stL4_40_49_3, stL4_40_49_4, stL4_40_49_5, stL4_40_49_6, stL4_40_49_7, stL4_40_49_8, stL4_40_49_9, stL4_40_49_10, stL4_40_49_11, stL4_40_49_12, stL4_40_49_13, stL4_40_49_14, stL4_40_49_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (G_40_49 ++ XZ_40_49) 266275 = qR4_40_49.getD 0 0 := by
  have hlen : csR_40_49.length = 3 := by decide +kernel
  have hfl : csR_40_49.flatten = G_40_49 ++ XZ_40_49 := by decide +kernel
  have hq : qR4_40_49.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_40_49 (fun k => qR4_40_49.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_40_49_0, stR4_40_49_1, stR4_40_49_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_40_49 ++ LWL_40_49) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_40_49 ++ XZ_40_49) 266275 := by
  rw [evL4_40_49, evR4_40_49]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
