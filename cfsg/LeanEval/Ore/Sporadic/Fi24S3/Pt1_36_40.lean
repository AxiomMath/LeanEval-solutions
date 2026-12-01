module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_36_40
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_36_40_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 0 []) (qL1_36_40.getD 1 0) = qL1_36_40.getD 0 0 := by decide +kernel

theorem stL1_36_40_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 1 []) (qL1_36_40.getD 2 0) = qL1_36_40.getD 1 0 := by decide +kernel

theorem stL1_36_40_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 2 []) (qL1_36_40.getD 3 0) = qL1_36_40.getD 2 0 := by decide +kernel

theorem stL1_36_40_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 3 []) (qL1_36_40.getD 4 0) = qL1_36_40.getD 3 0 := by decide +kernel

theorem stL1_36_40_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 4 []) (qL1_36_40.getD 5 0) = qL1_36_40.getD 4 0 := by decide +kernel

theorem stL1_36_40_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 5 []) (qL1_36_40.getD 6 0) = qL1_36_40.getD 5 0 := by decide +kernel

theorem stL1_36_40_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 6 []) (qL1_36_40.getD 7 0) = qL1_36_40.getD 6 0 := by decide +kernel

theorem stL1_36_40_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 7 []) (qL1_36_40.getD 8 0) = qL1_36_40.getD 7 0 := by decide +kernel

theorem stL1_36_40_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 8 []) (qL1_36_40.getD 9 0) = qL1_36_40.getD 8 0 := by decide +kernel

theorem stL1_36_40_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 9 []) (qL1_36_40.getD 10 0) = qL1_36_40.getD 9 0 := by decide +kernel

theorem stL1_36_40_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 10 []) (qL1_36_40.getD 11 0) = qL1_36_40.getD 10 0 := by decide +kernel

theorem stL1_36_40_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 11 []) (qL1_36_40.getD 12 0) = qL1_36_40.getD 11 0 := by decide +kernel

theorem stL1_36_40_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_36_40.getD 12 []) (qL1_36_40.getD 13 0) = qL1_36_40.getD 12 0 := by decide +kernel

theorem stR1_36_40_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_36_40.getD 0 []) (qR1_36_40.getD 1 0) = qR1_36_40.getD 0 0 := by decide +kernel

theorem stR1_36_40_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_36_40.getD 1 []) (qR1_36_40.getD 2 0) = qR1_36_40.getD 1 0 := by decide +kernel

theorem stR1_36_40_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_36_40.getD 2 []) (qR1_36_40.getD 3 0) = qR1_36_40.getD 2 0 := by decide +kernel

theorem evL1_36_40 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_36_40 ++ LWL_36_40) 305530 = qL1_36_40.getD 0 0 := by
  have hlen : csL_36_40.length = 13 := by decide +kernel
  have hfl : csL_36_40.flatten = XZ_36_40 ++ LWL_36_40 := by decide +kernel
  have hq : qL1_36_40.getD 13 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_36_40 (fun k => qL1_36_40.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_36_40_0, stL1_36_40_1, stL1_36_40_2, stL1_36_40_3, stL1_36_40_4, stL1_36_40_5, stL1_36_40_6, stL1_36_40_7, stL1_36_40_8, stL1_36_40_9, stL1_36_40_10, stL1_36_40_11, stL1_36_40_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_36_40 : apF (letN CFSG.KD.Fi24Net.NW) (G_36_40 ++ XZ_36_40) 305530 = qR1_36_40.getD 0 0 := by
  have hlen : csR_36_40.length = 3 := by decide +kernel
  have hfl : csR_36_40.flatten = G_36_40 ++ XZ_36_40 := by decide +kernel
  have hq : qR1_36_40.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_36_40 (fun k => qR1_36_40.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_36_40_0, stR1_36_40_1, stR1_36_40_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_36_40 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_36_40 ++ LWL_36_40) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_36_40 ++ XZ_36_40) 305530 := by
  rw [evL1_36_40, evR1_36_40]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
