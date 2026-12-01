module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_58_67
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_58_67_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 0 []) (qL1_58_67.getD 1 0) = qL1_58_67.getD 0 0 := by decide +kernel

theorem stL1_58_67_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 1 []) (qL1_58_67.getD 2 0) = qL1_58_67.getD 1 0 := by decide +kernel

theorem stL1_58_67_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 2 []) (qL1_58_67.getD 3 0) = qL1_58_67.getD 2 0 := by decide +kernel

theorem stL1_58_67_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 3 []) (qL1_58_67.getD 4 0) = qL1_58_67.getD 3 0 := by decide +kernel

theorem stL1_58_67_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 4 []) (qL1_58_67.getD 5 0) = qL1_58_67.getD 4 0 := by decide +kernel

theorem stL1_58_67_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 5 []) (qL1_58_67.getD 6 0) = qL1_58_67.getD 5 0 := by decide +kernel

theorem stL1_58_67_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 6 []) (qL1_58_67.getD 7 0) = qL1_58_67.getD 6 0 := by decide +kernel

theorem stL1_58_67_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 7 []) (qL1_58_67.getD 8 0) = qL1_58_67.getD 7 0 := by decide +kernel

theorem stL1_58_67_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 8 []) (qL1_58_67.getD 9 0) = qL1_58_67.getD 8 0 := by decide +kernel

theorem stL1_58_67_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 9 []) (qL1_58_67.getD 10 0) = qL1_58_67.getD 9 0 := by decide +kernel

theorem stL1_58_67_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 10 []) (qL1_58_67.getD 11 0) = qL1_58_67.getD 10 0 := by decide +kernel

theorem stL1_58_67_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 11 []) (qL1_58_67.getD 12 0) = qL1_58_67.getD 11 0 := by decide +kernel

theorem stL1_58_67_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 12 []) (qL1_58_67.getD 13 0) = qL1_58_67.getD 12 0 := by decide +kernel

theorem stL1_58_67_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 13 []) (qL1_58_67.getD 14 0) = qL1_58_67.getD 13 0 := by decide +kernel

theorem stL1_58_67_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 14 []) (qL1_58_67.getD 15 0) = qL1_58_67.getD 14 0 := by decide +kernel

theorem stL1_58_67_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 15 []) (qL1_58_67.getD 16 0) = qL1_58_67.getD 15 0 := by decide +kernel

theorem stR1_58_67_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 0 []) (qR1_58_67.getD 1 0) = qR1_58_67.getD 0 0 := by decide +kernel

theorem stR1_58_67_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 1 []) (qR1_58_67.getD 2 0) = qR1_58_67.getD 1 0 := by decide +kernel

theorem stR1_58_67_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 2 []) (qR1_58_67.getD 3 0) = qR1_58_67.getD 2 0 := by decide +kernel

theorem stR1_58_67_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 3 []) (qR1_58_67.getD 4 0) = qR1_58_67.getD 3 0 := by decide +kernel

theorem evL1_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_58_67 ++ LWL_58_67) 305530 = qL1_58_67.getD 0 0 := by
  have hlen : csL_58_67.length = 16 := by decide +kernel
  have hfl : csL_58_67.flatten = XZ_58_67 ++ LWL_58_67 := by decide +kernel
  have hq : qL1_58_67.getD 16 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_58_67 (fun k => qL1_58_67.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_58_67_0, stL1_58_67_1, stL1_58_67_2, stL1_58_67_3, stL1_58_67_4, stL1_58_67_5, stL1_58_67_6, stL1_58_67_7, stL1_58_67_8, stL1_58_67_9, stL1_58_67_10, stL1_58_67_11, stL1_58_67_12, stL1_58_67_13, stL1_58_67_14, stL1_58_67_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (G_58_67 ++ XZ_58_67) 305530 = qR1_58_67.getD 0 0 := by
  have hlen : csR_58_67.length = 4 := by decide +kernel
  have hfl : csR_58_67.flatten = G_58_67 ++ XZ_58_67 := by decide +kernel
  have hq : qR1_58_67.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_58_67 (fun k => qR1_58_67.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_58_67_0, stR1_58_67_1, stR1_58_67_2, stR1_58_67_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_58_67 ++ LWL_58_67) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_58_67 ++ XZ_58_67) 305530 := by
  rw [evL1_58_67, evR1_58_67]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
