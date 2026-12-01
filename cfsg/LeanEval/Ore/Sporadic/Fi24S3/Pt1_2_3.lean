module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_2_3
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_2_3_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 0 []) (qL1_2_3.getD 1 0) = qL1_2_3.getD 0 0 := by decide +kernel

theorem stL1_2_3_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 1 []) (qL1_2_3.getD 2 0) = qL1_2_3.getD 1 0 := by decide +kernel

theorem stL1_2_3_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 2 []) (qL1_2_3.getD 3 0) = qL1_2_3.getD 2 0 := by decide +kernel

theorem stL1_2_3_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 3 []) (qL1_2_3.getD 4 0) = qL1_2_3.getD 3 0 := by decide +kernel

theorem stL1_2_3_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 4 []) (qL1_2_3.getD 5 0) = qL1_2_3.getD 4 0 := by decide +kernel

theorem stL1_2_3_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 5 []) (qL1_2_3.getD 6 0) = qL1_2_3.getD 5 0 := by decide +kernel

theorem stL1_2_3_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 6 []) (qL1_2_3.getD 7 0) = qL1_2_3.getD 6 0 := by decide +kernel

theorem stL1_2_3_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 7 []) (qL1_2_3.getD 8 0) = qL1_2_3.getD 7 0 := by decide +kernel

theorem stL1_2_3_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 8 []) (qL1_2_3.getD 9 0) = qL1_2_3.getD 8 0 := by decide +kernel

theorem stL1_2_3_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 9 []) (qL1_2_3.getD 10 0) = qL1_2_3.getD 9 0 := by decide +kernel

theorem stL1_2_3_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 10 []) (qL1_2_3.getD 11 0) = qL1_2_3.getD 10 0 := by decide +kernel

theorem stL1_2_3_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 11 []) (qL1_2_3.getD 12 0) = qL1_2_3.getD 11 0 := by decide +kernel

theorem stL1_2_3_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 12 []) (qL1_2_3.getD 13 0) = qL1_2_3.getD 12 0 := by decide +kernel

theorem stR1_2_3_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 0 []) (qR1_2_3.getD 1 0) = qR1_2_3.getD 0 0 := by decide +kernel

theorem stR1_2_3_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 1 []) (qR1_2_3.getD 2 0) = qR1_2_3.getD 1 0 := by decide +kernel

theorem stR1_2_3_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 2 []) (qR1_2_3.getD 3 0) = qR1_2_3.getD 2 0 := by decide +kernel

theorem stR1_2_3_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 3 []) (qR1_2_3.getD 4 0) = qR1_2_3.getD 3 0 := by decide +kernel

theorem evL1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_2_3 ++ LWL_2_3) 305530 = qL1_2_3.getD 0 0 := by
  have hlen : csL_2_3.length = 13 := by decide +kernel
  have hfl : csL_2_3.flatten = XZ_2_3 ++ LWL_2_3 := by decide +kernel
  have hq : qL1_2_3.getD 13 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_2_3 (fun k => qL1_2_3.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_2_3_0, stL1_2_3_1, stL1_2_3_2, stL1_2_3_3, stL1_2_3_4, stL1_2_3_5, stL1_2_3_6, stL1_2_3_7, stL1_2_3_8, stL1_2_3_9, stL1_2_3_10, stL1_2_3_11, stL1_2_3_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (G_2_3 ++ XZ_2_3) 305530 = qR1_2_3.getD 0 0 := by
  have hlen : csR_2_3.length = 4 := by decide +kernel
  have hfl : csR_2_3.flatten = G_2_3 ++ XZ_2_3 := by decide +kernel
  have hq : qR1_2_3.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_2_3 (fun k => qR1_2_3.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_2_3_0, stR1_2_3_1, stR1_2_3_2, stR1_2_3_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_2_3 ++ LWL_2_3) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_2_3 ++ XZ_2_3) 305530 := by
  rw [evL1_2_3, evR1_2_3]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
