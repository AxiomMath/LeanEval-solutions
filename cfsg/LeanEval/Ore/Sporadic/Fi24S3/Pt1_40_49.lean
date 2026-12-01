module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_40_49
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_40_49_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 0 []) (qL1_40_49.getD 1 0) = qL1_40_49.getD 0 0 := by decide +kernel

theorem stL1_40_49_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 1 []) (qL1_40_49.getD 2 0) = qL1_40_49.getD 1 0 := by decide +kernel

theorem stL1_40_49_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 2 []) (qL1_40_49.getD 3 0) = qL1_40_49.getD 2 0 := by decide +kernel

theorem stL1_40_49_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 3 []) (qL1_40_49.getD 4 0) = qL1_40_49.getD 3 0 := by decide +kernel

theorem stL1_40_49_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 4 []) (qL1_40_49.getD 5 0) = qL1_40_49.getD 4 0 := by decide +kernel

theorem stL1_40_49_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 5 []) (qL1_40_49.getD 6 0) = qL1_40_49.getD 5 0 := by decide +kernel

theorem stL1_40_49_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 6 []) (qL1_40_49.getD 7 0) = qL1_40_49.getD 6 0 := by decide +kernel

theorem stL1_40_49_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 7 []) (qL1_40_49.getD 8 0) = qL1_40_49.getD 7 0 := by decide +kernel

theorem stL1_40_49_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 8 []) (qL1_40_49.getD 9 0) = qL1_40_49.getD 8 0 := by decide +kernel

theorem stL1_40_49_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 9 []) (qL1_40_49.getD 10 0) = qL1_40_49.getD 9 0 := by decide +kernel

theorem stL1_40_49_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 10 []) (qL1_40_49.getD 11 0) = qL1_40_49.getD 10 0 := by decide +kernel

theorem stL1_40_49_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 11 []) (qL1_40_49.getD 12 0) = qL1_40_49.getD 11 0 := by decide +kernel

theorem stL1_40_49_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 12 []) (qL1_40_49.getD 13 0) = qL1_40_49.getD 12 0 := by decide +kernel

theorem stL1_40_49_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 13 []) (qL1_40_49.getD 14 0) = qL1_40_49.getD 13 0 := by decide +kernel

theorem stL1_40_49_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 14 []) (qL1_40_49.getD 15 0) = qL1_40_49.getD 14 0 := by decide +kernel

theorem stL1_40_49_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_40_49.getD 15 []) (qL1_40_49.getD 16 0) = qL1_40_49.getD 15 0 := by decide +kernel

theorem stR1_40_49_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 0 []) (qR1_40_49.getD 1 0) = qR1_40_49.getD 0 0 := by decide +kernel

theorem stR1_40_49_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 1 []) (qR1_40_49.getD 2 0) = qR1_40_49.getD 1 0 := by decide +kernel

theorem stR1_40_49_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_40_49.getD 2 []) (qR1_40_49.getD 3 0) = qR1_40_49.getD 2 0 := by decide +kernel

theorem evL1_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_40_49 ++ LWL_40_49) 305530 = qL1_40_49.getD 0 0 := by
  have hlen : csL_40_49.length = 16 := by decide +kernel
  have hfl : csL_40_49.flatten = XZ_40_49 ++ LWL_40_49 := by decide +kernel
  have hq : qL1_40_49.getD 16 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_40_49 (fun k => qL1_40_49.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_40_49_0, stL1_40_49_1, stL1_40_49_2, stL1_40_49_3, stL1_40_49_4, stL1_40_49_5, stL1_40_49_6, stL1_40_49_7, stL1_40_49_8, stL1_40_49_9, stL1_40_49_10, stL1_40_49_11, stL1_40_49_12, stL1_40_49_13, stL1_40_49_14, stL1_40_49_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (G_40_49 ++ XZ_40_49) 305530 = qR1_40_49.getD 0 0 := by
  have hlen : csR_40_49.length = 3 := by decide +kernel
  have hfl : csR_40_49.flatten = G_40_49 ++ XZ_40_49 := by decide +kernel
  have hq : qR1_40_49.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_40_49 (fun k => qR1_40_49.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_40_49_0, stR1_40_49_1, stR1_40_49_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_40_49 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_40_49 ++ LWL_40_49) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_40_49 ++ XZ_40_49) 305530 := by
  rw [evL1_40_49, evR1_40_49]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
