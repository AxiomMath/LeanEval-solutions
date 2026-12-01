module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_26_31
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_26_31_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 0 []) (qL1_26_31.getD 1 0) = qL1_26_31.getD 0 0 := by decide +kernel

theorem stL1_26_31_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 1 []) (qL1_26_31.getD 2 0) = qL1_26_31.getD 1 0 := by decide +kernel

theorem stL1_26_31_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 2 []) (qL1_26_31.getD 3 0) = qL1_26_31.getD 2 0 := by decide +kernel

theorem stL1_26_31_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 3 []) (qL1_26_31.getD 4 0) = qL1_26_31.getD 3 0 := by decide +kernel

theorem stL1_26_31_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 4 []) (qL1_26_31.getD 5 0) = qL1_26_31.getD 4 0 := by decide +kernel

theorem stL1_26_31_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 5 []) (qL1_26_31.getD 6 0) = qL1_26_31.getD 5 0 := by decide +kernel

theorem stL1_26_31_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 6 []) (qL1_26_31.getD 7 0) = qL1_26_31.getD 6 0 := by decide +kernel

theorem stL1_26_31_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 7 []) (qL1_26_31.getD 8 0) = qL1_26_31.getD 7 0 := by decide +kernel

theorem stL1_26_31_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 8 []) (qL1_26_31.getD 9 0) = qL1_26_31.getD 8 0 := by decide +kernel

theorem stL1_26_31_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 9 []) (qL1_26_31.getD 10 0) = qL1_26_31.getD 9 0 := by decide +kernel

theorem stL1_26_31_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 10 []) (qL1_26_31.getD 11 0) = qL1_26_31.getD 10 0 := by decide +kernel

theorem stL1_26_31_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 11 []) (qL1_26_31.getD 12 0) = qL1_26_31.getD 11 0 := by decide +kernel

theorem stL1_26_31_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 12 []) (qL1_26_31.getD 13 0) = qL1_26_31.getD 12 0 := by decide +kernel

theorem stL1_26_31_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_26_31.getD 13 []) (qL1_26_31.getD 14 0) = qL1_26_31.getD 13 0 := by decide +kernel

theorem stR1_26_31_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 0 []) (qR1_26_31.getD 1 0) = qR1_26_31.getD 0 0 := by decide +kernel

theorem stR1_26_31_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 1 []) (qR1_26_31.getD 2 0) = qR1_26_31.getD 1 0 := by decide +kernel

theorem stR1_26_31_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_26_31.getD 2 []) (qR1_26_31.getD 3 0) = qR1_26_31.getD 2 0 := by decide +kernel

theorem evL1_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_26_31 ++ LWL_26_31) 305530 = qL1_26_31.getD 0 0 := by
  have hlen : csL_26_31.length = 14 := by decide +kernel
  have hfl : csL_26_31.flatten = XZ_26_31 ++ LWL_26_31 := by decide +kernel
  have hq : qL1_26_31.getD 14 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_26_31 (fun k => qL1_26_31.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_26_31_0, stL1_26_31_1, stL1_26_31_2, stL1_26_31_3, stL1_26_31_4, stL1_26_31_5, stL1_26_31_6, stL1_26_31_7, stL1_26_31_8, stL1_26_31_9, stL1_26_31_10, stL1_26_31_11, stL1_26_31_12, stL1_26_31_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (G_26_31 ++ XZ_26_31) 305530 = qR1_26_31.getD 0 0 := by
  have hlen : csR_26_31.length = 3 := by decide +kernel
  have hfl : csR_26_31.flatten = G_26_31 ++ XZ_26_31 := by decide +kernel
  have hq : qR1_26_31.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_26_31 (fun k => qR1_26_31.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_26_31_0, stR1_26_31_1, stR1_26_31_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_26_31 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_26_31 ++ LWL_26_31) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_26_31 ++ XZ_26_31) 305530 := by
  rw [evL1_26_31, evR1_26_31]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
