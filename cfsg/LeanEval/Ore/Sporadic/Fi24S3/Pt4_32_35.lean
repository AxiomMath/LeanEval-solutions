module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_32_35
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_32_35_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 0 []) (qL4_32_35.getD 1 0) = qL4_32_35.getD 0 0 := by decide +kernel

theorem stL4_32_35_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 1 []) (qL4_32_35.getD 2 0) = qL4_32_35.getD 1 0 := by decide +kernel

theorem stL4_32_35_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 2 []) (qL4_32_35.getD 3 0) = qL4_32_35.getD 2 0 := by decide +kernel

theorem stL4_32_35_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 3 []) (qL4_32_35.getD 4 0) = qL4_32_35.getD 3 0 := by decide +kernel

theorem stL4_32_35_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 4 []) (qL4_32_35.getD 5 0) = qL4_32_35.getD 4 0 := by decide +kernel

theorem stL4_32_35_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 5 []) (qL4_32_35.getD 6 0) = qL4_32_35.getD 5 0 := by decide +kernel

theorem stL4_32_35_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 6 []) (qL4_32_35.getD 7 0) = qL4_32_35.getD 6 0 := by decide +kernel

theorem stL4_32_35_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 7 []) (qL4_32_35.getD 8 0) = qL4_32_35.getD 7 0 := by decide +kernel

theorem stL4_32_35_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 8 []) (qL4_32_35.getD 9 0) = qL4_32_35.getD 8 0 := by decide +kernel

theorem stL4_32_35_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 9 []) (qL4_32_35.getD 10 0) = qL4_32_35.getD 9 0 := by decide +kernel

theorem stL4_32_35_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 10 []) (qL4_32_35.getD 11 0) = qL4_32_35.getD 10 0 := by decide +kernel

theorem stL4_32_35_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 11 []) (qL4_32_35.getD 12 0) = qL4_32_35.getD 11 0 := by decide +kernel

theorem stL4_32_35_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 12 []) (qL4_32_35.getD 13 0) = qL4_32_35.getD 12 0 := by decide +kernel

theorem stL4_32_35_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 13 []) (qL4_32_35.getD 14 0) = qL4_32_35.getD 13 0 := by decide +kernel

theorem stL4_32_35_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 14 []) (qL4_32_35.getD 15 0) = qL4_32_35.getD 14 0 := by decide +kernel

theorem stL4_32_35_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 15 []) (qL4_32_35.getD 16 0) = qL4_32_35.getD 15 0 := by decide +kernel

theorem stL4_32_35_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 16 []) (qL4_32_35.getD 17 0) = qL4_32_35.getD 16 0 := by decide +kernel

theorem stL4_32_35_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 17 []) (qL4_32_35.getD 18 0) = qL4_32_35.getD 17 0 := by decide +kernel

theorem stL4_32_35_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 18 []) (qL4_32_35.getD 19 0) = qL4_32_35.getD 18 0 := by decide +kernel

theorem stL4_32_35_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_32_35.getD 19 []) (qL4_32_35.getD 20 0) = qL4_32_35.getD 19 0 := by decide +kernel

theorem stR4_32_35_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_32_35.getD 0 []) (qR4_32_35.getD 1 0) = qR4_32_35.getD 0 0 := by decide +kernel

theorem stR4_32_35_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_32_35.getD 1 []) (qR4_32_35.getD 2 0) = qR4_32_35.getD 1 0 := by decide +kernel

theorem evL4_32_35 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_32_35 ++ LWL_32_35) 266275 = qL4_32_35.getD 0 0 := by
  have hlen : csL_32_35.length = 20 := by decide +kernel
  have hfl : csL_32_35.flatten = XZ_32_35 ++ LWL_32_35 := by decide +kernel
  have hq : qL4_32_35.getD 20 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_32_35 (fun k => qL4_32_35.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_32_35_0, stL4_32_35_1, stL4_32_35_2, stL4_32_35_3, stL4_32_35_4, stL4_32_35_5, stL4_32_35_6, stL4_32_35_7, stL4_32_35_8, stL4_32_35_9, stL4_32_35_10, stL4_32_35_11, stL4_32_35_12, stL4_32_35_13, stL4_32_35_14, stL4_32_35_15, stL4_32_35_16, stL4_32_35_17, stL4_32_35_18, stL4_32_35_19])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_32_35 : apF (letN CFSG.KD.Fi24Net.NW) (G_32_35 ++ XZ_32_35) 266275 = qR4_32_35.getD 0 0 := by
  have hlen : csR_32_35.length = 2 := by decide +kernel
  have hfl : csR_32_35.flatten = G_32_35 ++ XZ_32_35 := by decide +kernel
  have hq : qR4_32_35.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_32_35 (fun k => qR4_32_35.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_32_35_0, stR4_32_35_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_32_35 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_32_35 ++ LWL_32_35) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_32_35 ++ XZ_32_35) 266275 := by
  rw [evL4_32_35, evR4_32_35]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
