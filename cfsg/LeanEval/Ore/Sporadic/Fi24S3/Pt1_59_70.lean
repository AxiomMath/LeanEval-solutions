module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_59_70
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_59_70_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 0 []) (qL1_59_70.getD 1 0) = qL1_59_70.getD 0 0 := by decide +kernel

theorem stL1_59_70_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 1 []) (qL1_59_70.getD 2 0) = qL1_59_70.getD 1 0 := by decide +kernel

theorem stL1_59_70_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 2 []) (qL1_59_70.getD 3 0) = qL1_59_70.getD 2 0 := by decide +kernel

theorem stL1_59_70_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 3 []) (qL1_59_70.getD 4 0) = qL1_59_70.getD 3 0 := by decide +kernel

theorem stL1_59_70_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 4 []) (qL1_59_70.getD 5 0) = qL1_59_70.getD 4 0 := by decide +kernel

theorem stL1_59_70_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 5 []) (qL1_59_70.getD 6 0) = qL1_59_70.getD 5 0 := by decide +kernel

theorem stL1_59_70_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 6 []) (qL1_59_70.getD 7 0) = qL1_59_70.getD 6 0 := by decide +kernel

theorem stL1_59_70_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 7 []) (qL1_59_70.getD 8 0) = qL1_59_70.getD 7 0 := by decide +kernel

theorem stL1_59_70_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 8 []) (qL1_59_70.getD 9 0) = qL1_59_70.getD 8 0 := by decide +kernel

theorem stL1_59_70_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 9 []) (qL1_59_70.getD 10 0) = qL1_59_70.getD 9 0 := by decide +kernel

theorem stL1_59_70_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 10 []) (qL1_59_70.getD 11 0) = qL1_59_70.getD 10 0 := by decide +kernel

theorem stL1_59_70_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 11 []) (qL1_59_70.getD 12 0) = qL1_59_70.getD 11 0 := by decide +kernel

theorem stL1_59_70_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 12 []) (qL1_59_70.getD 13 0) = qL1_59_70.getD 12 0 := by decide +kernel

theorem stL1_59_70_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 13 []) (qL1_59_70.getD 14 0) = qL1_59_70.getD 13 0 := by decide +kernel

theorem stR1_59_70_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 0 []) (qR1_59_70.getD 1 0) = qR1_59_70.getD 0 0 := by decide +kernel

theorem stR1_59_70_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 1 []) (qR1_59_70.getD 2 0) = qR1_59_70.getD 1 0 := by decide +kernel

theorem stR1_59_70_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 2 []) (qR1_59_70.getD 3 0) = qR1_59_70.getD 2 0 := by decide +kernel

theorem stR1_59_70_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 3 []) (qR1_59_70.getD 4 0) = qR1_59_70.getD 3 0 := by decide +kernel

theorem stR1_59_70_4 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 4 []) (qR1_59_70.getD 5 0) = qR1_59_70.getD 4 0 := by decide +kernel

theorem evL1_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_59_70 ++ LWL_59_70) 305530 = qL1_59_70.getD 0 0 := by
  have hlen : csL_59_70.length = 14 := by decide +kernel
  have hfl : csL_59_70.flatten = XZ_59_70 ++ LWL_59_70 := by decide +kernel
  have hq : qL1_59_70.getD 14 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_59_70 (fun k => qL1_59_70.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_59_70_0, stL1_59_70_1, stL1_59_70_2, stL1_59_70_3, stL1_59_70_4, stL1_59_70_5, stL1_59_70_6, stL1_59_70_7, stL1_59_70_8, stL1_59_70_9, stL1_59_70_10, stL1_59_70_11, stL1_59_70_12, stL1_59_70_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (G_59_70 ++ XZ_59_70) 305530 = qR1_59_70.getD 0 0 := by
  have hlen : csR_59_70.length = 5 := by decide +kernel
  have hfl : csR_59_70.flatten = G_59_70 ++ XZ_59_70 := by decide +kernel
  have hq : qR1_59_70.getD 5 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_59_70 (fun k => qR1_59_70.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_59_70_0, stR1_59_70_1, stR1_59_70_2, stR1_59_70_3, stR1_59_70_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_59_70 ++ LWL_59_70) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_59_70 ++ XZ_59_70) 305530 := by
  rw [evL1_59_70, evR1_59_70]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
