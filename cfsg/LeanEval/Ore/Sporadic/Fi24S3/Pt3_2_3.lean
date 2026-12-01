module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_2_3
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_2_3_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 0 []) (qL3_2_3.getD 1 0) = qL3_2_3.getD 0 0 := by decide +kernel

theorem stL3_2_3_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 1 []) (qL3_2_3.getD 2 0) = qL3_2_3.getD 1 0 := by decide +kernel

theorem stL3_2_3_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 2 []) (qL3_2_3.getD 3 0) = qL3_2_3.getD 2 0 := by decide +kernel

theorem stL3_2_3_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 3 []) (qL3_2_3.getD 4 0) = qL3_2_3.getD 3 0 := by decide +kernel

theorem stL3_2_3_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 4 []) (qL3_2_3.getD 5 0) = qL3_2_3.getD 4 0 := by decide +kernel

theorem stL3_2_3_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 5 []) (qL3_2_3.getD 6 0) = qL3_2_3.getD 5 0 := by decide +kernel

theorem stL3_2_3_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 6 []) (qL3_2_3.getD 7 0) = qL3_2_3.getD 6 0 := by decide +kernel

theorem stL3_2_3_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 7 []) (qL3_2_3.getD 8 0) = qL3_2_3.getD 7 0 := by decide +kernel

theorem stL3_2_3_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 8 []) (qL3_2_3.getD 9 0) = qL3_2_3.getD 8 0 := by decide +kernel

theorem stL3_2_3_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 9 []) (qL3_2_3.getD 10 0) = qL3_2_3.getD 9 0 := by decide +kernel

theorem stL3_2_3_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 10 []) (qL3_2_3.getD 11 0) = qL3_2_3.getD 10 0 := by decide +kernel

theorem stL3_2_3_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 11 []) (qL3_2_3.getD 12 0) = qL3_2_3.getD 11 0 := by decide +kernel

theorem stL3_2_3_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_2_3.getD 12 []) (qL3_2_3.getD 13 0) = qL3_2_3.getD 12 0 := by decide +kernel

theorem stR3_2_3_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 0 []) (qR3_2_3.getD 1 0) = qR3_2_3.getD 0 0 := by decide +kernel

theorem stR3_2_3_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 1 []) (qR3_2_3.getD 2 0) = qR3_2_3.getD 1 0 := by decide +kernel

theorem stR3_2_3_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 2 []) (qR3_2_3.getD 3 0) = qR3_2_3.getD 2 0 := by decide +kernel

theorem stR3_2_3_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_2_3.getD 3 []) (qR3_2_3.getD 4 0) = qR3_2_3.getD 3 0 := by decide +kernel

theorem evL3_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_2_3 ++ LWL_2_3) 221549 = qL3_2_3.getD 0 0 := by
  have hlen : csL_2_3.length = 13 := by decide +kernel
  have hfl : csL_2_3.flatten = XZ_2_3 ++ LWL_2_3 := by decide +kernel
  have hq : qL3_2_3.getD 13 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_2_3 (fun k => qL3_2_3.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_2_3_0, stL3_2_3_1, stL3_2_3_2, stL3_2_3_3, stL3_2_3_4, stL3_2_3_5, stL3_2_3_6, stL3_2_3_7, stL3_2_3_8, stL3_2_3_9, stL3_2_3_10, stL3_2_3_11, stL3_2_3_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (G_2_3 ++ XZ_2_3) 221549 = qR3_2_3.getD 0 0 := by
  have hlen : csR_2_3.length = 4 := by decide +kernel
  have hfl : csR_2_3.flatten = G_2_3 ++ XZ_2_3 := by decide +kernel
  have hq : qR3_2_3.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_2_3 (fun k => qR3_2_3.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_2_3_0, stR3_2_3_1, stR3_2_3_2, stR3_2_3_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_2_3 ++ LWL_2_3) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_2_3 ++ XZ_2_3) 221549 := by
  rw [evL3_2_3, evR3_2_3]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
