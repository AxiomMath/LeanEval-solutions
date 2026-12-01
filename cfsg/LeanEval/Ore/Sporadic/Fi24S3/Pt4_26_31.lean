module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_26_31
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_26_31_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 0 []) (qL4_26_31.getD 1 0) = qL4_26_31.getD 0 0 := by decide +kernel

theorem stL4_26_31_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 1 []) (qL4_26_31.getD 2 0) = qL4_26_31.getD 1 0 := by decide +kernel

theorem stL4_26_31_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 2 []) (qL4_26_31.getD 3 0) = qL4_26_31.getD 2 0 := by decide +kernel

theorem stL4_26_31_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 3 []) (qL4_26_31.getD 4 0) = qL4_26_31.getD 3 0 := by decide +kernel

theorem stL4_26_31_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 4 []) (qL4_26_31.getD 5 0) = qL4_26_31.getD 4 0 := by decide +kernel

theorem stL4_26_31_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 5 []) (qL4_26_31.getD 6 0) = qL4_26_31.getD 5 0 := by decide +kernel

theorem stL4_26_31_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 6 []) (qL4_26_31.getD 7 0) = qL4_26_31.getD 6 0 := by decide +kernel

theorem stL4_26_31_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 7 []) (qL4_26_31.getD 8 0) = qL4_26_31.getD 7 0 := by decide +kernel

theorem stL4_26_31_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 8 []) (qL4_26_31.getD 9 0) = qL4_26_31.getD 8 0 := by decide +kernel

theorem stL4_26_31_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 9 []) (qL4_26_31.getD 10 0) = qL4_26_31.getD 9 0 := by decide +kernel

theorem stL4_26_31_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 10 []) (qL4_26_31.getD 11 0) = qL4_26_31.getD 10 0 := by decide +kernel

theorem stL4_26_31_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 11 []) (qL4_26_31.getD 12 0) = qL4_26_31.getD 11 0 := by decide +kernel

theorem stL4_26_31_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 12 []) (qL4_26_31.getD 13 0) = qL4_26_31.getD 12 0 := by decide +kernel

theorem stL4_26_31_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 13 []) (qL4_26_31.getD 14 0) = qL4_26_31.getD 13 0 := by decide +kernel

theorem stR4_26_31_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 0 []) (qR4_26_31.getD 1 0) = qR4_26_31.getD 0 0 := by decide +kernel

theorem stR4_26_31_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 1 []) (qR4_26_31.getD 2 0) = qR4_26_31.getD 1 0 := by decide +kernel

theorem stR4_26_31_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 2 []) (qR4_26_31.getD 3 0) = qR4_26_31.getD 2 0 := by decide +kernel

theorem evL4_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_26_31 ++ LWL_26_31) 266275 = qL4_26_31.getD 0 0 := by
  have hlen : csL_26_31.length = 14 := by decide +kernel
  have hfl : csL_26_31.flatten = XZ_26_31 ++ LWL_26_31 := by decide +kernel
  have hq : qL4_26_31.getD 14 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_26_31 (fun k => qL4_26_31.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_26_31_0, stL4_26_31_1, stL4_26_31_2, stL4_26_31_3, stL4_26_31_4, stL4_26_31_5, stL4_26_31_6, stL4_26_31_7, stL4_26_31_8, stL4_26_31_9, stL4_26_31_10, stL4_26_31_11, stL4_26_31_12, stL4_26_31_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (G_26_31 ++ XZ_26_31) 266275 = qR4_26_31.getD 0 0 := by
  have hlen : csR_26_31.length = 3 := by decide +kernel
  have hfl : csR_26_31.flatten = G_26_31 ++ XZ_26_31 := by decide +kernel
  have hq : qR4_26_31.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_26_31 (fun k => qR4_26_31.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_26_31_0, stR4_26_31_1, stR4_26_31_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_26_31 ++ LWL_26_31) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_26_31 ++ XZ_26_31) 266275 := by
  rw [evL4_26_31, evR4_26_31]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
