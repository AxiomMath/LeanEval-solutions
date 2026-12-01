module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_19_26
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_19_26_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 0 []) (qL2_19_26.getD 1 0) = qL2_19_26.getD 0 0 := by decide +kernel

theorem stL2_19_26_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 1 []) (qL2_19_26.getD 2 0) = qL2_19_26.getD 1 0 := by decide +kernel

theorem stL2_19_26_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 2 []) (qL2_19_26.getD 3 0) = qL2_19_26.getD 2 0 := by decide +kernel

theorem stL2_19_26_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 3 []) (qL2_19_26.getD 4 0) = qL2_19_26.getD 3 0 := by decide +kernel

theorem stL2_19_26_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 4 []) (qL2_19_26.getD 5 0) = qL2_19_26.getD 4 0 := by decide +kernel

theorem stL2_19_26_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 5 []) (qL2_19_26.getD 6 0) = qL2_19_26.getD 5 0 := by decide +kernel

theorem stL2_19_26_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 6 []) (qL2_19_26.getD 7 0) = qL2_19_26.getD 6 0 := by decide +kernel

theorem stL2_19_26_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 7 []) (qL2_19_26.getD 8 0) = qL2_19_26.getD 7 0 := by decide +kernel

theorem stL2_19_26_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 8 []) (qL2_19_26.getD 9 0) = qL2_19_26.getD 8 0 := by decide +kernel

theorem stL2_19_26_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 9 []) (qL2_19_26.getD 10 0) = qL2_19_26.getD 9 0 := by decide +kernel

theorem stL2_19_26_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 10 []) (qL2_19_26.getD 11 0) = qL2_19_26.getD 10 0 := by decide +kernel

theorem stL2_19_26_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 11 []) (qL2_19_26.getD 12 0) = qL2_19_26.getD 11 0 := by decide +kernel

theorem stL2_19_26_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 12 []) (qL2_19_26.getD 13 0) = qL2_19_26.getD 12 0 := by decide +kernel

theorem stL2_19_26_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 13 []) (qL2_19_26.getD 14 0) = qL2_19_26.getD 13 0 := by decide +kernel

theorem stL2_19_26_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 14 []) (qL2_19_26.getD 15 0) = qL2_19_26.getD 14 0 := by decide +kernel

theorem stL2_19_26_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_19_26.getD 15 []) (qL2_19_26.getD 16 0) = qL2_19_26.getD 15 0 := by decide +kernel

theorem stR2_19_26_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_19_26.getD 0 []) (qR2_19_26.getD 1 0) = qR2_19_26.getD 0 0 := by decide +kernel

theorem stR2_19_26_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_19_26.getD 1 []) (qR2_19_26.getD 2 0) = qR2_19_26.getD 1 0 := by decide +kernel

theorem evL2_19_26 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_19_26 ++ LWL_19_26) 5604 = qL2_19_26.getD 0 0 := by
  have hlen : csL_19_26.length = 16 := by decide +kernel
  have hfl : csL_19_26.flatten = XZ_19_26 ++ LWL_19_26 := by decide +kernel
  have hq : qL2_19_26.getD 16 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_19_26 (fun k => qL2_19_26.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_19_26_0, stL2_19_26_1, stL2_19_26_2, stL2_19_26_3, stL2_19_26_4, stL2_19_26_5, stL2_19_26_6, stL2_19_26_7, stL2_19_26_8, stL2_19_26_9, stL2_19_26_10, stL2_19_26_11, stL2_19_26_12, stL2_19_26_13, stL2_19_26_14, stL2_19_26_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_19_26 : apF (letN CFSG.KD.Fi24Net.NW) (G_19_26 ++ XZ_19_26) 5604 = qR2_19_26.getD 0 0 := by
  have hlen : csR_19_26.length = 2 := by decide +kernel
  have hfl : csR_19_26.flatten = G_19_26 ++ XZ_19_26 := by decide +kernel
  have hq : qR2_19_26.getD 2 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_19_26 (fun k => qR2_19_26.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_19_26_0, stR2_19_26_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_19_26 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_19_26 ++ LWL_19_26) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_19_26 ++ XZ_19_26) 5604 := by
  rw [evL2_19_26, evR2_19_26]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
