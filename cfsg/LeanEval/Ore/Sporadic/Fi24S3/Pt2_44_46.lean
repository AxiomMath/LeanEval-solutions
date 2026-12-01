module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_44_46
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_44_46_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 0 []) (qL2_44_46.getD 1 0) = qL2_44_46.getD 0 0 := by decide +kernel

theorem stL2_44_46_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 1 []) (qL2_44_46.getD 2 0) = qL2_44_46.getD 1 0 := by decide +kernel

theorem stL2_44_46_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 2 []) (qL2_44_46.getD 3 0) = qL2_44_46.getD 2 0 := by decide +kernel

theorem stL2_44_46_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 3 []) (qL2_44_46.getD 4 0) = qL2_44_46.getD 3 0 := by decide +kernel

theorem stL2_44_46_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 4 []) (qL2_44_46.getD 5 0) = qL2_44_46.getD 4 0 := by decide +kernel

theorem stL2_44_46_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 5 []) (qL2_44_46.getD 6 0) = qL2_44_46.getD 5 0 := by decide +kernel

theorem stL2_44_46_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 6 []) (qL2_44_46.getD 7 0) = qL2_44_46.getD 6 0 := by decide +kernel

theorem stL2_44_46_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 7 []) (qL2_44_46.getD 8 0) = qL2_44_46.getD 7 0 := by decide +kernel

theorem stL2_44_46_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 8 []) (qL2_44_46.getD 9 0) = qL2_44_46.getD 8 0 := by decide +kernel

theorem stL2_44_46_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 9 []) (qL2_44_46.getD 10 0) = qL2_44_46.getD 9 0 := by decide +kernel

theorem stL2_44_46_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 10 []) (qL2_44_46.getD 11 0) = qL2_44_46.getD 10 0 := by decide +kernel

theorem stL2_44_46_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 11 []) (qL2_44_46.getD 12 0) = qL2_44_46.getD 11 0 := by decide +kernel

theorem stL2_44_46_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 12 []) (qL2_44_46.getD 13 0) = qL2_44_46.getD 12 0 := by decide +kernel

theorem stL2_44_46_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 13 []) (qL2_44_46.getD 14 0) = qL2_44_46.getD 13 0 := by decide +kernel

theorem stR2_44_46_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 0 []) (qR2_44_46.getD 1 0) = qR2_44_46.getD 0 0 := by decide +kernel

theorem stR2_44_46_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 1 []) (qR2_44_46.getD 2 0) = qR2_44_46.getD 1 0 := by decide +kernel

theorem stR2_44_46_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 2 []) (qR2_44_46.getD 3 0) = qR2_44_46.getD 2 0 := by decide +kernel

theorem stR2_44_46_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 3 []) (qR2_44_46.getD 4 0) = qR2_44_46.getD 3 0 := by decide +kernel

theorem evL2_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_46 ++ LWL_44_46) 5604 = qL2_44_46.getD 0 0 := by
  have hlen : csL_44_46.length = 14 := by decide +kernel
  have hfl : csL_44_46.flatten = XZ_44_46 ++ LWL_44_46 := by decide +kernel
  have hq : qL2_44_46.getD 14 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_44_46 (fun k => qL2_44_46.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_44_46_0, stL2_44_46_1, stL2_44_46_2, stL2_44_46_3, stL2_44_46_4, stL2_44_46_5, stL2_44_46_6, stL2_44_46_7, stL2_44_46_8, stL2_44_46_9, stL2_44_46_10, stL2_44_46_11, stL2_44_46_12, stL2_44_46_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (G_44_46 ++ XZ_44_46) 5604 = qR2_44_46.getD 0 0 := by
  have hlen : csR_44_46.length = 4 := by decide +kernel
  have hfl : csR_44_46.flatten = G_44_46 ++ XZ_44_46 := by decide +kernel
  have hq : qR2_44_46.getD 4 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_44_46 (fun k => qR2_44_46.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_44_46_0, stR2_44_46_1, stR2_44_46_2, stR2_44_46_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_46 ++ LWL_44_46) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_44_46 ++ XZ_44_46) 5604 := by
  rw [evL2_44_46, evR2_44_46]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
