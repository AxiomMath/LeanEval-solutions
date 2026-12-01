module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_39_47
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_39_47_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 0 []) (qL3_39_47.getD 1 0) = qL3_39_47.getD 0 0 := by decide +kernel

theorem stL3_39_47_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 1 []) (qL3_39_47.getD 2 0) = qL3_39_47.getD 1 0 := by decide +kernel

theorem stL3_39_47_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 2 []) (qL3_39_47.getD 3 0) = qL3_39_47.getD 2 0 := by decide +kernel

theorem stL3_39_47_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 3 []) (qL3_39_47.getD 4 0) = qL3_39_47.getD 3 0 := by decide +kernel

theorem stL3_39_47_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 4 []) (qL3_39_47.getD 5 0) = qL3_39_47.getD 4 0 := by decide +kernel

theorem stL3_39_47_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 5 []) (qL3_39_47.getD 6 0) = qL3_39_47.getD 5 0 := by decide +kernel

theorem stL3_39_47_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 6 []) (qL3_39_47.getD 7 0) = qL3_39_47.getD 6 0 := by decide +kernel

theorem stL3_39_47_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 7 []) (qL3_39_47.getD 8 0) = qL3_39_47.getD 7 0 := by decide +kernel

theorem stL3_39_47_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 8 []) (qL3_39_47.getD 9 0) = qL3_39_47.getD 8 0 := by decide +kernel

theorem stL3_39_47_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 9 []) (qL3_39_47.getD 10 0) = qL3_39_47.getD 9 0 := by decide +kernel

theorem stL3_39_47_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 10 []) (qL3_39_47.getD 11 0) = qL3_39_47.getD 10 0 := by decide +kernel

theorem stL3_39_47_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 11 []) (qL3_39_47.getD 12 0) = qL3_39_47.getD 11 0 := by decide +kernel

theorem stL3_39_47_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 12 []) (qL3_39_47.getD 13 0) = qL3_39_47.getD 12 0 := by decide +kernel

theorem stL3_39_47_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 13 []) (qL3_39_47.getD 14 0) = qL3_39_47.getD 13 0 := by decide +kernel

theorem stL3_39_47_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 14 []) (qL3_39_47.getD 15 0) = qL3_39_47.getD 14 0 := by decide +kernel

theorem stL3_39_47_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 15 []) (qL3_39_47.getD 16 0) = qL3_39_47.getD 15 0 := by decide +kernel

theorem stL3_39_47_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_39_47.getD 16 []) (qL3_39_47.getD 17 0) = qL3_39_47.getD 16 0 := by decide +kernel

theorem stR3_39_47_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 0 []) (qR3_39_47.getD 1 0) = qR3_39_47.getD 0 0 := by decide +kernel

theorem stR3_39_47_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 1 []) (qR3_39_47.getD 2 0) = qR3_39_47.getD 1 0 := by decide +kernel

theorem stR3_39_47_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 2 []) (qR3_39_47.getD 3 0) = qR3_39_47.getD 2 0 := by decide +kernel

theorem stR3_39_47_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_39_47.getD 3 []) (qR3_39_47.getD 4 0) = qR3_39_47.getD 3 0 := by decide +kernel

theorem evL3_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_39_47 ++ LWL_39_47) 221549 = qL3_39_47.getD 0 0 := by
  have hlen : csL_39_47.length = 17 := by decide +kernel
  have hfl : csL_39_47.flatten = XZ_39_47 ++ LWL_39_47 := by decide +kernel
  have hq : qL3_39_47.getD 17 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_39_47 (fun k => qL3_39_47.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_39_47_0, stL3_39_47_1, stL3_39_47_2, stL3_39_47_3, stL3_39_47_4, stL3_39_47_5, stL3_39_47_6, stL3_39_47_7, stL3_39_47_8, stL3_39_47_9, stL3_39_47_10, stL3_39_47_11, stL3_39_47_12, stL3_39_47_13, stL3_39_47_14, stL3_39_47_15, stL3_39_47_16])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (G_39_47 ++ XZ_39_47) 221549 = qR3_39_47.getD 0 0 := by
  have hlen : csR_39_47.length = 4 := by decide +kernel
  have hfl : csR_39_47.flatten = G_39_47 ++ XZ_39_47 := by decide +kernel
  have hq : qR3_39_47.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_39_47 (fun k => qR3_39_47.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_39_47_0, stR3_39_47_1, stR3_39_47_2, stR3_39_47_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_39_47 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_39_47 ++ LWL_39_47) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_39_47 ++ XZ_39_47) 221549 := by
  rw [evL3_39_47, evR3_39_47]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
