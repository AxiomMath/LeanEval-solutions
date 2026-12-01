module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_4_5
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_4_5_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 0 []) (qL1_4_5.getD 1 0) = qL1_4_5.getD 0 0 := by decide +kernel

theorem stL1_4_5_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 1 []) (qL1_4_5.getD 2 0) = qL1_4_5.getD 1 0 := by decide +kernel

theorem stL1_4_5_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 2 []) (qL1_4_5.getD 3 0) = qL1_4_5.getD 2 0 := by decide +kernel

theorem stL1_4_5_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 3 []) (qL1_4_5.getD 4 0) = qL1_4_5.getD 3 0 := by decide +kernel

theorem stL1_4_5_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 4 []) (qL1_4_5.getD 5 0) = qL1_4_5.getD 4 0 := by decide +kernel

theorem stL1_4_5_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 5 []) (qL1_4_5.getD 6 0) = qL1_4_5.getD 5 0 := by decide +kernel

theorem stL1_4_5_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 6 []) (qL1_4_5.getD 7 0) = qL1_4_5.getD 6 0 := by decide +kernel

theorem stL1_4_5_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 7 []) (qL1_4_5.getD 8 0) = qL1_4_5.getD 7 0 := by decide +kernel

theorem stL1_4_5_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 8 []) (qL1_4_5.getD 9 0) = qL1_4_5.getD 8 0 := by decide +kernel

theorem stL1_4_5_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 9 []) (qL1_4_5.getD 10 0) = qL1_4_5.getD 9 0 := by decide +kernel

theorem stL1_4_5_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 10 []) (qL1_4_5.getD 11 0) = qL1_4_5.getD 10 0 := by decide +kernel

theorem stL1_4_5_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 11 []) (qL1_4_5.getD 12 0) = qL1_4_5.getD 11 0 := by decide +kernel

theorem stL1_4_5_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 12 []) (qL1_4_5.getD 13 0) = qL1_4_5.getD 12 0 := by decide +kernel

theorem stL1_4_5_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_4_5.getD 13 []) (qL1_4_5.getD 14 0) = qL1_4_5.getD 13 0 := by decide +kernel

theorem stR1_4_5_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_4_5.getD 0 []) (qR1_4_5.getD 1 0) = qR1_4_5.getD 0 0 := by decide +kernel

theorem stR1_4_5_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_4_5.getD 1 []) (qR1_4_5.getD 2 0) = qR1_4_5.getD 1 0 := by decide +kernel

theorem stR1_4_5_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_4_5.getD 2 []) (qR1_4_5.getD 3 0) = qR1_4_5.getD 2 0 := by decide +kernel

theorem evL1_4_5 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_4_5 ++ LWL_4_5) 305530 = qL1_4_5.getD 0 0 := by
  have hlen : csL_4_5.length = 14 := by decide +kernel
  have hfl : csL_4_5.flatten = XZ_4_5 ++ LWL_4_5 := by decide +kernel
  have hq : qL1_4_5.getD 14 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_4_5 (fun k => qL1_4_5.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_4_5_0, stL1_4_5_1, stL1_4_5_2, stL1_4_5_3, stL1_4_5_4, stL1_4_5_5, stL1_4_5_6, stL1_4_5_7, stL1_4_5_8, stL1_4_5_9, stL1_4_5_10, stL1_4_5_11, stL1_4_5_12, stL1_4_5_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_4_5 : apF (letN CFSG.KD.Fi24Net.NW) (G_4_5 ++ XZ_4_5) 305530 = qR1_4_5.getD 0 0 := by
  have hlen : csR_4_5.length = 3 := by decide +kernel
  have hfl : csR_4_5.flatten = G_4_5 ++ XZ_4_5 := by decide +kernel
  have hq : qR1_4_5.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_4_5 (fun k => qR1_4_5.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_4_5_0, stR1_4_5_1, stR1_4_5_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_4_5 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_4_5 ++ LWL_4_5) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_4_5 ++ XZ_4_5) 305530 := by
  rw [evL1_4_5, evR1_4_5]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
