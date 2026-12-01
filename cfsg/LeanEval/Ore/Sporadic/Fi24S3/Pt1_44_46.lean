module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_44_46
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_44_46_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 0 []) (qL1_44_46.getD 1 0) = qL1_44_46.getD 0 0 := by decide +kernel

theorem stL1_44_46_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 1 []) (qL1_44_46.getD 2 0) = qL1_44_46.getD 1 0 := by decide +kernel

theorem stL1_44_46_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 2 []) (qL1_44_46.getD 3 0) = qL1_44_46.getD 2 0 := by decide +kernel

theorem stL1_44_46_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 3 []) (qL1_44_46.getD 4 0) = qL1_44_46.getD 3 0 := by decide +kernel

theorem stL1_44_46_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 4 []) (qL1_44_46.getD 5 0) = qL1_44_46.getD 4 0 := by decide +kernel

theorem stL1_44_46_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 5 []) (qL1_44_46.getD 6 0) = qL1_44_46.getD 5 0 := by decide +kernel

theorem stL1_44_46_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 6 []) (qL1_44_46.getD 7 0) = qL1_44_46.getD 6 0 := by decide +kernel

theorem stL1_44_46_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 7 []) (qL1_44_46.getD 8 0) = qL1_44_46.getD 7 0 := by decide +kernel

theorem stL1_44_46_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 8 []) (qL1_44_46.getD 9 0) = qL1_44_46.getD 8 0 := by decide +kernel

theorem stL1_44_46_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 9 []) (qL1_44_46.getD 10 0) = qL1_44_46.getD 9 0 := by decide +kernel

theorem stL1_44_46_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 10 []) (qL1_44_46.getD 11 0) = qL1_44_46.getD 10 0 := by decide +kernel

theorem stL1_44_46_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 11 []) (qL1_44_46.getD 12 0) = qL1_44_46.getD 11 0 := by decide +kernel

theorem stL1_44_46_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 12 []) (qL1_44_46.getD 13 0) = qL1_44_46.getD 12 0 := by decide +kernel

theorem stL1_44_46_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_44_46.getD 13 []) (qL1_44_46.getD 14 0) = qL1_44_46.getD 13 0 := by decide +kernel

theorem stR1_44_46_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 0 []) (qR1_44_46.getD 1 0) = qR1_44_46.getD 0 0 := by decide +kernel

theorem stR1_44_46_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 1 []) (qR1_44_46.getD 2 0) = qR1_44_46.getD 1 0 := by decide +kernel

theorem stR1_44_46_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 2 []) (qR1_44_46.getD 3 0) = qR1_44_46.getD 2 0 := by decide +kernel

theorem stR1_44_46_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_44_46.getD 3 []) (qR1_44_46.getD 4 0) = qR1_44_46.getD 3 0 := by decide +kernel

theorem evL1_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_46 ++ LWL_44_46) 305530 = qL1_44_46.getD 0 0 := by
  have hlen : csL_44_46.length = 14 := by decide +kernel
  have hfl : csL_44_46.flatten = XZ_44_46 ++ LWL_44_46 := by decide +kernel
  have hq : qL1_44_46.getD 14 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_44_46 (fun k => qL1_44_46.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_44_46_0, stL1_44_46_1, stL1_44_46_2, stL1_44_46_3, stL1_44_46_4, stL1_44_46_5, stL1_44_46_6, stL1_44_46_7, stL1_44_46_8, stL1_44_46_9, stL1_44_46_10, stL1_44_46_11, stL1_44_46_12, stL1_44_46_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (G_44_46 ++ XZ_44_46) 305530 = qR1_44_46.getD 0 0 := by
  have hlen : csR_44_46.length = 4 := by decide +kernel
  have hfl : csR_44_46.flatten = G_44_46 ++ XZ_44_46 := by decide +kernel
  have hq : qR1_44_46.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_44_46 (fun k => qR1_44_46.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_44_46_0, stR1_44_46_1, stR1_44_46_2, stR1_44_46_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_44_46 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_44_46 ++ LWL_44_46) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_44_46 ++ XZ_44_46) 305530 := by
  rw [evL1_44_46, evR1_44_46]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
