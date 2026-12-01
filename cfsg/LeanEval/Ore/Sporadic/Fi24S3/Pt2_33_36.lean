module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_33_36
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_33_36_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 0 []) (qL2_33_36.getD 1 0) = qL2_33_36.getD 0 0 := by decide +kernel

theorem stL2_33_36_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 1 []) (qL2_33_36.getD 2 0) = qL2_33_36.getD 1 0 := by decide +kernel

theorem stL2_33_36_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 2 []) (qL2_33_36.getD 3 0) = qL2_33_36.getD 2 0 := by decide +kernel

theorem stL2_33_36_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 3 []) (qL2_33_36.getD 4 0) = qL2_33_36.getD 3 0 := by decide +kernel

theorem stL2_33_36_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 4 []) (qL2_33_36.getD 5 0) = qL2_33_36.getD 4 0 := by decide +kernel

theorem stL2_33_36_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 5 []) (qL2_33_36.getD 6 0) = qL2_33_36.getD 5 0 := by decide +kernel

theorem stL2_33_36_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 6 []) (qL2_33_36.getD 7 0) = qL2_33_36.getD 6 0 := by decide +kernel

theorem stL2_33_36_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 7 []) (qL2_33_36.getD 8 0) = qL2_33_36.getD 7 0 := by decide +kernel

theorem stL2_33_36_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 8 []) (qL2_33_36.getD 9 0) = qL2_33_36.getD 8 0 := by decide +kernel

theorem stL2_33_36_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 9 []) (qL2_33_36.getD 10 0) = qL2_33_36.getD 9 0 := by decide +kernel

theorem stL2_33_36_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 10 []) (qL2_33_36.getD 11 0) = qL2_33_36.getD 10 0 := by decide +kernel

theorem stL2_33_36_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 11 []) (qL2_33_36.getD 12 0) = qL2_33_36.getD 11 0 := by decide +kernel

theorem stL2_33_36_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 12 []) (qL2_33_36.getD 13 0) = qL2_33_36.getD 12 0 := by decide +kernel

theorem stL2_33_36_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 13 []) (qL2_33_36.getD 14 0) = qL2_33_36.getD 13 0 := by decide +kernel

theorem stL2_33_36_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 14 []) (qL2_33_36.getD 15 0) = qL2_33_36.getD 14 0 := by decide +kernel

theorem stL2_33_36_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 15 []) (qL2_33_36.getD 16 0) = qL2_33_36.getD 15 0 := by decide +kernel

theorem stL2_33_36_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_33_36.getD 16 []) (qL2_33_36.getD 17 0) = qL2_33_36.getD 16 0 := by decide +kernel

theorem stR2_33_36_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_33_36.getD 0 []) (qR2_33_36.getD 1 0) = qR2_33_36.getD 0 0 := by decide +kernel

theorem stR2_33_36_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_33_36.getD 1 []) (qR2_33_36.getD 2 0) = qR2_33_36.getD 1 0 := by decide +kernel

theorem stR2_33_36_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_33_36.getD 2 []) (qR2_33_36.getD 3 0) = qR2_33_36.getD 2 0 := by decide +kernel

theorem evL2_33_36 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_33_36 ++ LWL_33_36) 5604 = qL2_33_36.getD 0 0 := by
  have hlen : csL_33_36.length = 17 := by decide +kernel
  have hfl : csL_33_36.flatten = XZ_33_36 ++ LWL_33_36 := by decide +kernel
  have hq : qL2_33_36.getD 17 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_33_36 (fun k => qL2_33_36.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_33_36_0, stL2_33_36_1, stL2_33_36_2, stL2_33_36_3, stL2_33_36_4, stL2_33_36_5, stL2_33_36_6, stL2_33_36_7, stL2_33_36_8, stL2_33_36_9, stL2_33_36_10, stL2_33_36_11, stL2_33_36_12, stL2_33_36_13, stL2_33_36_14, stL2_33_36_15, stL2_33_36_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_33_36 : apF (letN CFSG.KD.Fi24Net.NW) (G_33_36 ++ XZ_33_36) 5604 = qR2_33_36.getD 0 0 := by
  have hlen : csR_33_36.length = 3 := by decide +kernel
  have hfl : csR_33_36.flatten = G_33_36 ++ XZ_33_36 := by decide +kernel
  have hq : qR2_33_36.getD 3 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_33_36 (fun k => qR2_33_36.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_33_36_0, stR2_33_36_1, stR2_33_36_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_33_36 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_33_36 ++ LWL_33_36) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_33_36 ++ XZ_33_36) 5604 := by
  rw [evL2_33_36, evR2_33_36]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
