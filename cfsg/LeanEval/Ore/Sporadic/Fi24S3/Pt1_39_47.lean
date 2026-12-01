module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_39_47
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_39_47_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 0 []) (qL1_39_47.getD 1 0) = qL1_39_47.getD 0 0 := by decide +kernel

theorem stL1_39_47_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 1 []) (qL1_39_47.getD 2 0) = qL1_39_47.getD 1 0 := by decide +kernel

theorem stL1_39_47_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 2 []) (qL1_39_47.getD 3 0) = qL1_39_47.getD 2 0 := by decide +kernel

theorem stL1_39_47_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 3 []) (qL1_39_47.getD 4 0) = qL1_39_47.getD 3 0 := by decide +kernel

theorem stL1_39_47_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 4 []) (qL1_39_47.getD 5 0) = qL1_39_47.getD 4 0 := by decide +kernel

theorem stL1_39_47_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 5 []) (qL1_39_47.getD 6 0) = qL1_39_47.getD 5 0 := by decide +kernel

theorem stL1_39_47_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 6 []) (qL1_39_47.getD 7 0) = qL1_39_47.getD 6 0 := by decide +kernel

theorem stL1_39_47_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 7 []) (qL1_39_47.getD 8 0) = qL1_39_47.getD 7 0 := by decide +kernel

theorem stL1_39_47_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 8 []) (qL1_39_47.getD 9 0) = qL1_39_47.getD 8 0 := by decide +kernel

theorem stL1_39_47_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 9 []) (qL1_39_47.getD 10 0) = qL1_39_47.getD 9 0 := by decide +kernel

theorem stL1_39_47_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 10 []) (qL1_39_47.getD 11 0) = qL1_39_47.getD 10 0 := by decide +kernel

theorem stL1_39_47_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 11 []) (qL1_39_47.getD 12 0) = qL1_39_47.getD 11 0 := by decide +kernel

theorem stL1_39_47_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 12 []) (qL1_39_47.getD 13 0) = qL1_39_47.getD 12 0 := by decide +kernel

theorem stL1_39_47_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 13 []) (qL1_39_47.getD 14 0) = qL1_39_47.getD 13 0 := by decide +kernel

theorem stL1_39_47_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 14 []) (qL1_39_47.getD 15 0) = qL1_39_47.getD 14 0 := by decide +kernel

theorem stL1_39_47_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 15 []) (qL1_39_47.getD 16 0) = qL1_39_47.getD 15 0 := by decide +kernel

theorem stL1_39_47_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 16 []) (qL1_39_47.getD 17 0) = qL1_39_47.getD 16 0 := by decide +kernel

theorem stR1_39_47_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 0 []) (qR1_39_47.getD 1 0) = qR1_39_47.getD 0 0 := by decide +kernel

theorem stR1_39_47_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 1 []) (qR1_39_47.getD 2 0) = qR1_39_47.getD 1 0 := by decide +kernel

theorem stR1_39_47_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 2 []) (qR1_39_47.getD 3 0) = qR1_39_47.getD 2 0 := by decide +kernel

theorem stR1_39_47_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 3 []) (qR1_39_47.getD 4 0) = qR1_39_47.getD 3 0 := by decide +kernel

theorem evL1_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_39_47 ++ LWL_39_47) 305530 = qL1_39_47.getD 0 0 := by
  have hlen : csL_39_47.length = 17 := by decide +kernel
  have hfl : csL_39_47.flatten = XZ_39_47 ++ LWL_39_47 := by decide +kernel
  have hq : qL1_39_47.getD 17 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_39_47 (fun k => qL1_39_47.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_39_47_0, stL1_39_47_1, stL1_39_47_2, stL1_39_47_3, stL1_39_47_4, stL1_39_47_5, stL1_39_47_6, stL1_39_47_7, stL1_39_47_8, stL1_39_47_9, stL1_39_47_10, stL1_39_47_11, stL1_39_47_12, stL1_39_47_13, stL1_39_47_14, stL1_39_47_15, stL1_39_47_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (G_39_47 ++ XZ_39_47) 305530 = qR1_39_47.getD 0 0 := by
  have hlen : csR_39_47.length = 4 := by decide +kernel
  have hfl : csR_39_47.flatten = G_39_47 ++ XZ_39_47 := by decide +kernel
  have hq : qR1_39_47.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_39_47 (fun k => qR1_39_47.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_39_47_0, stR1_39_47_1, stR1_39_47_2, stR1_39_47_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_39_47 ++ LWL_39_47) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_39_47 ++ XZ_39_47) 305530 := by
  rw [evL1_39_47, evR1_39_47]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
