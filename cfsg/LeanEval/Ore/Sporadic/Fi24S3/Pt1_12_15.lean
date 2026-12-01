module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_12_15
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_12_15_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 0 []) (qL1_12_15.getD 1 0) = qL1_12_15.getD 0 0 := by decide +kernel

theorem stL1_12_15_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 1 []) (qL1_12_15.getD 2 0) = qL1_12_15.getD 1 0 := by decide +kernel

theorem stL1_12_15_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 2 []) (qL1_12_15.getD 3 0) = qL1_12_15.getD 2 0 := by decide +kernel

theorem stL1_12_15_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 3 []) (qL1_12_15.getD 4 0) = qL1_12_15.getD 3 0 := by decide +kernel

theorem stL1_12_15_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 4 []) (qL1_12_15.getD 5 0) = qL1_12_15.getD 4 0 := by decide +kernel

theorem stL1_12_15_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 5 []) (qL1_12_15.getD 6 0) = qL1_12_15.getD 5 0 := by decide +kernel

theorem stL1_12_15_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 6 []) (qL1_12_15.getD 7 0) = qL1_12_15.getD 6 0 := by decide +kernel

theorem stL1_12_15_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 7 []) (qL1_12_15.getD 8 0) = qL1_12_15.getD 7 0 := by decide +kernel

theorem stL1_12_15_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 8 []) (qL1_12_15.getD 9 0) = qL1_12_15.getD 8 0 := by decide +kernel

theorem stL1_12_15_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 9 []) (qL1_12_15.getD 10 0) = qL1_12_15.getD 9 0 := by decide +kernel

theorem stL1_12_15_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 10 []) (qL1_12_15.getD 11 0) = qL1_12_15.getD 10 0 := by decide +kernel

theorem stL1_12_15_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 11 []) (qL1_12_15.getD 12 0) = qL1_12_15.getD 11 0 := by decide +kernel

theorem stL1_12_15_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_12_15.getD 12 []) (qL1_12_15.getD 13 0) = qL1_12_15.getD 12 0 := by decide +kernel

theorem stR1_12_15_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_15.getD 0 []) (qR1_12_15.getD 1 0) = qR1_12_15.getD 0 0 := by decide +kernel

theorem stR1_12_15_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_12_15.getD 1 []) (qR1_12_15.getD 2 0) = qR1_12_15.getD 1 0 := by decide +kernel

theorem evL1_12_15 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_15 ++ LWL_12_15) 305530 = qL1_12_15.getD 0 0 := by
  have hlen : csL_12_15.length = 13 := by decide +kernel
  have hfl : csL_12_15.flatten = XZ_12_15 ++ LWL_12_15 := by decide +kernel
  have hq : qL1_12_15.getD 13 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_12_15 (fun k => qL1_12_15.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_12_15_0, stL1_12_15_1, stL1_12_15_2, stL1_12_15_3, stL1_12_15_4, stL1_12_15_5, stL1_12_15_6, stL1_12_15_7, stL1_12_15_8, stL1_12_15_9, stL1_12_15_10, stL1_12_15_11, stL1_12_15_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_12_15 : apF (letN CFSG.KD.Fi24Net.NW) (G_12_15 ++ XZ_12_15) 305530 = qR1_12_15.getD 0 0 := by
  have hlen : csR_12_15.length = 2 := by decide +kernel
  have hfl : csR_12_15.flatten = G_12_15 ++ XZ_12_15 := by decide +kernel
  have hq : qR1_12_15.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_12_15 (fun k => qR1_12_15.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_12_15_0, stR1_12_15_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_12_15 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_12_15 ++ LWL_12_15) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_12_15 ++ XZ_12_15) 305530 := by
  rw [evL1_12_15, evR1_12_15]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
