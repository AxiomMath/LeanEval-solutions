module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_66_74
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_66_74_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 0 []) (qL1_66_74.getD 1 0) = qL1_66_74.getD 0 0 := by decide +kernel

theorem stL1_66_74_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 1 []) (qL1_66_74.getD 2 0) = qL1_66_74.getD 1 0 := by decide +kernel

theorem stL1_66_74_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 2 []) (qL1_66_74.getD 3 0) = qL1_66_74.getD 2 0 := by decide +kernel

theorem stL1_66_74_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 3 []) (qL1_66_74.getD 4 0) = qL1_66_74.getD 3 0 := by decide +kernel

theorem stL1_66_74_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 4 []) (qL1_66_74.getD 5 0) = qL1_66_74.getD 4 0 := by decide +kernel

theorem stL1_66_74_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 5 []) (qL1_66_74.getD 6 0) = qL1_66_74.getD 5 0 := by decide +kernel

theorem stL1_66_74_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 6 []) (qL1_66_74.getD 7 0) = qL1_66_74.getD 6 0 := by decide +kernel

theorem stL1_66_74_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 7 []) (qL1_66_74.getD 8 0) = qL1_66_74.getD 7 0 := by decide +kernel

theorem stL1_66_74_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 8 []) (qL1_66_74.getD 9 0) = qL1_66_74.getD 8 0 := by decide +kernel

theorem stL1_66_74_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 9 []) (qL1_66_74.getD 10 0) = qL1_66_74.getD 9 0 := by decide +kernel

theorem stL1_66_74_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 10 []) (qL1_66_74.getD 11 0) = qL1_66_74.getD 10 0 := by decide +kernel

theorem stL1_66_74_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 11 []) (qL1_66_74.getD 12 0) = qL1_66_74.getD 11 0 := by decide +kernel

theorem stL1_66_74_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 12 []) (qL1_66_74.getD 13 0) = qL1_66_74.getD 12 0 := by decide +kernel

theorem stL1_66_74_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 13 []) (qL1_66_74.getD 14 0) = qL1_66_74.getD 13 0 := by decide +kernel

theorem stL1_66_74_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 14 []) (qL1_66_74.getD 15 0) = qL1_66_74.getD 14 0 := by decide +kernel

theorem stL1_66_74_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 15 []) (qL1_66_74.getD 16 0) = qL1_66_74.getD 15 0 := by decide +kernel

theorem stL1_66_74_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 16 []) (qL1_66_74.getD 17 0) = qL1_66_74.getD 16 0 := by decide +kernel

theorem stL1_66_74_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 17 []) (qL1_66_74.getD 18 0) = qL1_66_74.getD 17 0 := by decide +kernel

theorem stR1_66_74_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_74.getD 0 []) (qR1_66_74.getD 1 0) = qR1_66_74.getD 0 0 := by decide +kernel

theorem stR1_66_74_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_74.getD 1 []) (qR1_66_74.getD 2 0) = qR1_66_74.getD 1 0 := by decide +kernel

theorem evL1_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_74 ++ LWL_66_74) 305530 = qL1_66_74.getD 0 0 := by
  have hlen : csL_66_74.length = 18 := by decide +kernel
  have hfl : csL_66_74.flatten = XZ_66_74 ++ LWL_66_74 := by decide +kernel
  have hq : qL1_66_74.getD 18 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_66_74 (fun k => qL1_66_74.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_66_74_0, stL1_66_74_1, stL1_66_74_2, stL1_66_74_3, stL1_66_74_4, stL1_66_74_5, stL1_66_74_6, stL1_66_74_7, stL1_66_74_8, stL1_66_74_9, stL1_66_74_10, stL1_66_74_11, stL1_66_74_12, stL1_66_74_13, stL1_66_74_14, stL1_66_74_15, stL1_66_74_16, stL1_66_74_17])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (G_66_74 ++ XZ_66_74) 305530 = qR1_66_74.getD 0 0 := by
  have hlen : csR_66_74.length = 2 := by decide +kernel
  have hfl : csR_66_74.flatten = G_66_74 ++ XZ_66_74 := by decide +kernel
  have hq : qR1_66_74.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_66_74 (fun k => qR1_66_74.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_66_74_0, stR1_66_74_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_74 ++ LWL_66_74) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_66_74 ++ XZ_66_74) 305530 := by
  rw [evL1_66_74, evR1_66_74]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
