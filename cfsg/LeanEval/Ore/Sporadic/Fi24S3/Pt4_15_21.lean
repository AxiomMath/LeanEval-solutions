module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_15_21
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_15_21_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 0 []) (qL4_15_21.getD 1 0) = qL4_15_21.getD 0 0 := by decide +kernel

theorem stL4_15_21_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 1 []) (qL4_15_21.getD 2 0) = qL4_15_21.getD 1 0 := by decide +kernel

theorem stL4_15_21_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 2 []) (qL4_15_21.getD 3 0) = qL4_15_21.getD 2 0 := by decide +kernel

theorem stL4_15_21_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 3 []) (qL4_15_21.getD 4 0) = qL4_15_21.getD 3 0 := by decide +kernel

theorem stL4_15_21_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 4 []) (qL4_15_21.getD 5 0) = qL4_15_21.getD 4 0 := by decide +kernel

theorem stL4_15_21_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 5 []) (qL4_15_21.getD 6 0) = qL4_15_21.getD 5 0 := by decide +kernel

theorem stL4_15_21_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 6 []) (qL4_15_21.getD 7 0) = qL4_15_21.getD 6 0 := by decide +kernel

theorem stL4_15_21_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 7 []) (qL4_15_21.getD 8 0) = qL4_15_21.getD 7 0 := by decide +kernel

theorem stL4_15_21_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 8 []) (qL4_15_21.getD 9 0) = qL4_15_21.getD 8 0 := by decide +kernel

theorem stL4_15_21_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 9 []) (qL4_15_21.getD 10 0) = qL4_15_21.getD 9 0 := by decide +kernel

theorem stL4_15_21_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 10 []) (qL4_15_21.getD 11 0) = qL4_15_21.getD 10 0 := by decide +kernel

theorem stL4_15_21_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 11 []) (qL4_15_21.getD 12 0) = qL4_15_21.getD 11 0 := by decide +kernel

theorem stL4_15_21_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 12 []) (qL4_15_21.getD 13 0) = qL4_15_21.getD 12 0 := by decide +kernel

theorem stL4_15_21_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 13 []) (qL4_15_21.getD 14 0) = qL4_15_21.getD 13 0 := by decide +kernel

theorem stL4_15_21_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 14 []) (qL4_15_21.getD 15 0) = qL4_15_21.getD 14 0 := by decide +kernel

theorem stL4_15_21_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 15 []) (qL4_15_21.getD 16 0) = qL4_15_21.getD 15 0 := by decide +kernel

theorem stL4_15_21_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 16 []) (qL4_15_21.getD 17 0) = qL4_15_21.getD 16 0 := by decide +kernel

theorem stL4_15_21_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 17 []) (qL4_15_21.getD 18 0) = qL4_15_21.getD 17 0 := by decide +kernel

theorem stL4_15_21_18 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 18 []) (qL4_15_21.getD 19 0) = qL4_15_21.getD 18 0 := by decide +kernel

theorem stL4_15_21_19 : apF (letN CFSG.KD.Fi24Net.NW) (csL_15_21.getD 19 []) (qL4_15_21.getD 20 0) = qL4_15_21.getD 19 0 := by decide +kernel

theorem stR4_15_21_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_15_21.getD 0 []) (qR4_15_21.getD 1 0) = qR4_15_21.getD 0 0 := by decide +kernel

theorem stR4_15_21_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_15_21.getD 1 []) (qR4_15_21.getD 2 0) = qR4_15_21.getD 1 0 := by decide +kernel

theorem evL4_15_21 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_15_21 ++ LWL_15_21) 266275 = qL4_15_21.getD 0 0 := by
  have hlen : csL_15_21.length = 20 := by decide +kernel
  have hfl : csL_15_21.flatten = XZ_15_21 ++ LWL_15_21 := by decide +kernel
  have hq : qL4_15_21.getD 20 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_15_21 (fun k => qL4_15_21.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_15_21_0, stL4_15_21_1, stL4_15_21_2, stL4_15_21_3, stL4_15_21_4, stL4_15_21_5, stL4_15_21_6, stL4_15_21_7, stL4_15_21_8, stL4_15_21_9, stL4_15_21_10, stL4_15_21_11, stL4_15_21_12, stL4_15_21_13, stL4_15_21_14, stL4_15_21_15, stL4_15_21_16, stL4_15_21_17, stL4_15_21_18, stL4_15_21_19])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_15_21 : apF (letN CFSG.KD.Fi24Net.NW) (G_15_21 ++ XZ_15_21) 266275 = qR4_15_21.getD 0 0 := by
  have hlen : csR_15_21.length = 2 := by decide +kernel
  have hfl : csR_15_21.flatten = G_15_21 ++ XZ_15_21 := by decide +kernel
  have hq : qR4_15_21.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_15_21 (fun k => qR4_15_21.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_15_21_0, stR4_15_21_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_15_21 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_15_21 ++ LWL_15_21) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_15_21 ++ XZ_15_21) 266275 := by
  rw [evL4_15_21, evR4_15_21]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
