module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_58_67
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_58_67_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 0 []) (qL5_58_67.getD 1 0) = qL5_58_67.getD 0 0 := by decide +kernel

theorem stL5_58_67_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 1 []) (qL5_58_67.getD 2 0) = qL5_58_67.getD 1 0 := by decide +kernel

theorem stL5_58_67_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 2 []) (qL5_58_67.getD 3 0) = qL5_58_67.getD 2 0 := by decide +kernel

theorem stL5_58_67_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 3 []) (qL5_58_67.getD 4 0) = qL5_58_67.getD 3 0 := by decide +kernel

theorem stL5_58_67_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 4 []) (qL5_58_67.getD 5 0) = qL5_58_67.getD 4 0 := by decide +kernel

theorem stL5_58_67_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 5 []) (qL5_58_67.getD 6 0) = qL5_58_67.getD 5 0 := by decide +kernel

theorem stL5_58_67_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 6 []) (qL5_58_67.getD 7 0) = qL5_58_67.getD 6 0 := by decide +kernel

theorem stL5_58_67_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 7 []) (qL5_58_67.getD 8 0) = qL5_58_67.getD 7 0 := by decide +kernel

theorem stL5_58_67_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 8 []) (qL5_58_67.getD 9 0) = qL5_58_67.getD 8 0 := by decide +kernel

theorem stL5_58_67_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 9 []) (qL5_58_67.getD 10 0) = qL5_58_67.getD 9 0 := by decide +kernel

theorem stL5_58_67_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 10 []) (qL5_58_67.getD 11 0) = qL5_58_67.getD 10 0 := by decide +kernel

theorem stL5_58_67_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 11 []) (qL5_58_67.getD 12 0) = qL5_58_67.getD 11 0 := by decide +kernel

theorem stL5_58_67_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 12 []) (qL5_58_67.getD 13 0) = qL5_58_67.getD 12 0 := by decide +kernel

theorem stL5_58_67_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 13 []) (qL5_58_67.getD 14 0) = qL5_58_67.getD 13 0 := by decide +kernel

theorem stL5_58_67_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 14 []) (qL5_58_67.getD 15 0) = qL5_58_67.getD 14 0 := by decide +kernel

theorem stL5_58_67_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_58_67.getD 15 []) (qL5_58_67.getD 16 0) = qL5_58_67.getD 15 0 := by decide +kernel

theorem stR5_58_67_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 0 []) (qR5_58_67.getD 1 0) = qR5_58_67.getD 0 0 := by decide +kernel

theorem stR5_58_67_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 1 []) (qR5_58_67.getD 2 0) = qR5_58_67.getD 1 0 := by decide +kernel

theorem stR5_58_67_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 2 []) (qR5_58_67.getD 3 0) = qR5_58_67.getD 2 0 := by decide +kernel

theorem stR5_58_67_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_58_67.getD 3 []) (qR5_58_67.getD 4 0) = qR5_58_67.getD 3 0 := by decide +kernel

theorem evL5_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_58_67 ++ LWL_58_67) 186844 = qL5_58_67.getD 0 0 := by
  have hlen : csL_58_67.length = 16 := by decide +kernel
  have hfl : csL_58_67.flatten = XZ_58_67 ++ LWL_58_67 := by decide +kernel
  have hq : qL5_58_67.getD 16 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_58_67 (fun k => qL5_58_67.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_58_67_0, stL5_58_67_1, stL5_58_67_2, stL5_58_67_3, stL5_58_67_4, stL5_58_67_5, stL5_58_67_6, stL5_58_67_7, stL5_58_67_8, stL5_58_67_9, stL5_58_67_10, stL5_58_67_11, stL5_58_67_12, stL5_58_67_13, stL5_58_67_14, stL5_58_67_15])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (G_58_67 ++ XZ_58_67) 186844 = qR5_58_67.getD 0 0 := by
  have hlen : csR_58_67.length = 4 := by decide +kernel
  have hfl : csR_58_67.flatten = G_58_67 ++ XZ_58_67 := by decide +kernel
  have hq : qR5_58_67.getD 4 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_58_67 (fun k => qR5_58_67.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_58_67_0, stR5_58_67_1, stR5_58_67_2, stR5_58_67_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_58_67 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_58_67 ++ LWL_58_67) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_58_67 ++ XZ_58_67) 186844 := by
  rw [evL5_58_67, evR5_58_67]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
