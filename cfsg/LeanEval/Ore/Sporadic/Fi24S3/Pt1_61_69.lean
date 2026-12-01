module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_61_69
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_61_69_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 0 []) (qL1_61_69.getD 1 0) = qL1_61_69.getD 0 0 := by decide +kernel

theorem stL1_61_69_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 1 []) (qL1_61_69.getD 2 0) = qL1_61_69.getD 1 0 := by decide +kernel

theorem stL1_61_69_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 2 []) (qL1_61_69.getD 3 0) = qL1_61_69.getD 2 0 := by decide +kernel

theorem stL1_61_69_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 3 []) (qL1_61_69.getD 4 0) = qL1_61_69.getD 3 0 := by decide +kernel

theorem stL1_61_69_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 4 []) (qL1_61_69.getD 5 0) = qL1_61_69.getD 4 0 := by decide +kernel

theorem stL1_61_69_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 5 []) (qL1_61_69.getD 6 0) = qL1_61_69.getD 5 0 := by decide +kernel

theorem stL1_61_69_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 6 []) (qL1_61_69.getD 7 0) = qL1_61_69.getD 6 0 := by decide +kernel

theorem stL1_61_69_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 7 []) (qL1_61_69.getD 8 0) = qL1_61_69.getD 7 0 := by decide +kernel

theorem stL1_61_69_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 8 []) (qL1_61_69.getD 9 0) = qL1_61_69.getD 8 0 := by decide +kernel

theorem stL1_61_69_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 9 []) (qL1_61_69.getD 10 0) = qL1_61_69.getD 9 0 := by decide +kernel

theorem stL1_61_69_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 10 []) (qL1_61_69.getD 11 0) = qL1_61_69.getD 10 0 := by decide +kernel

theorem stL1_61_69_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 11 []) (qL1_61_69.getD 12 0) = qL1_61_69.getD 11 0 := by decide +kernel

theorem stL1_61_69_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 12 []) (qL1_61_69.getD 13 0) = qL1_61_69.getD 12 0 := by decide +kernel

theorem stL1_61_69_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 13 []) (qL1_61_69.getD 14 0) = qL1_61_69.getD 13 0 := by decide +kernel

theorem stL1_61_69_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 14 []) (qL1_61_69.getD 15 0) = qL1_61_69.getD 14 0 := by decide +kernel

theorem stL1_61_69_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 15 []) (qL1_61_69.getD 16 0) = qL1_61_69.getD 15 0 := by decide +kernel

theorem stL1_61_69_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_61_69.getD 16 []) (qL1_61_69.getD 17 0) = qL1_61_69.getD 16 0 := by decide +kernel

theorem stR1_61_69_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_61_69.getD 0 []) (qR1_61_69.getD 1 0) = qR1_61_69.getD 0 0 := by decide +kernel

theorem stR1_61_69_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_61_69.getD 1 []) (qR1_61_69.getD 2 0) = qR1_61_69.getD 1 0 := by decide +kernel

theorem stR1_61_69_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_61_69.getD 2 []) (qR1_61_69.getD 3 0) = qR1_61_69.getD 2 0 := by decide +kernel

theorem evL1_61_69 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_61_69 ++ LWL_61_69) 305530 = qL1_61_69.getD 0 0 := by
  have hlen : csL_61_69.length = 17 := by decide +kernel
  have hfl : csL_61_69.flatten = XZ_61_69 ++ LWL_61_69 := by decide +kernel
  have hq : qL1_61_69.getD 17 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_61_69 (fun k => qL1_61_69.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_61_69_0, stL1_61_69_1, stL1_61_69_2, stL1_61_69_3, stL1_61_69_4, stL1_61_69_5, stL1_61_69_6, stL1_61_69_7, stL1_61_69_8, stL1_61_69_9, stL1_61_69_10, stL1_61_69_11, stL1_61_69_12, stL1_61_69_13, stL1_61_69_14, stL1_61_69_15, stL1_61_69_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_61_69 : apF (letN CFSG.KD.Fi24Net.NW) (G_61_69 ++ XZ_61_69) 305530 = qR1_61_69.getD 0 0 := by
  have hlen : csR_61_69.length = 3 := by decide +kernel
  have hfl : csR_61_69.flatten = G_61_69 ++ XZ_61_69 := by decide +kernel
  have hq : qR1_61_69.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_61_69 (fun k => qR1_61_69.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_61_69_0, stR1_61_69_1, stR1_61_69_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_61_69 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_61_69 ++ LWL_61_69) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_61_69 ++ XZ_61_69) 305530 := by
  rw [evL1_61_69, evR1_61_69]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
