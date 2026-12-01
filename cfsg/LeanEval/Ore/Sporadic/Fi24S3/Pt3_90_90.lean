module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_90_90
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_90_90_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 0 []) (qL3_90_90.getD 1 0) = qL3_90_90.getD 0 0 := by decide +kernel

theorem stL3_90_90_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 1 []) (qL3_90_90.getD 2 0) = qL3_90_90.getD 1 0 := by decide +kernel

theorem stL3_90_90_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 2 []) (qL3_90_90.getD 3 0) = qL3_90_90.getD 2 0 := by decide +kernel

theorem stL3_90_90_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 3 []) (qL3_90_90.getD 4 0) = qL3_90_90.getD 3 0 := by decide +kernel

theorem stL3_90_90_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 4 []) (qL3_90_90.getD 5 0) = qL3_90_90.getD 4 0 := by decide +kernel

theorem stL3_90_90_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 5 []) (qL3_90_90.getD 6 0) = qL3_90_90.getD 5 0 := by decide +kernel

theorem stL3_90_90_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 6 []) (qL3_90_90.getD 7 0) = qL3_90_90.getD 6 0 := by decide +kernel

theorem stL3_90_90_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 7 []) (qL3_90_90.getD 8 0) = qL3_90_90.getD 7 0 := by decide +kernel

theorem stL3_90_90_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 8 []) (qL3_90_90.getD 9 0) = qL3_90_90.getD 8 0 := by decide +kernel

theorem stL3_90_90_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 9 []) (qL3_90_90.getD 10 0) = qL3_90_90.getD 9 0 := by decide +kernel

theorem stL3_90_90_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 10 []) (qL3_90_90.getD 11 0) = qL3_90_90.getD 10 0 := by decide +kernel

theorem stL3_90_90_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 11 []) (qL3_90_90.getD 12 0) = qL3_90_90.getD 11 0 := by decide +kernel

theorem stL3_90_90_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 12 []) (qL3_90_90.getD 13 0) = qL3_90_90.getD 12 0 := by decide +kernel

theorem stL3_90_90_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_90_90.getD 13 []) (qL3_90_90.getD 14 0) = qL3_90_90.getD 13 0 := by decide +kernel

theorem stR3_90_90_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_90_90.getD 0 []) (qR3_90_90.getD 1 0) = qR3_90_90.getD 0 0 := by decide +kernel

theorem stR3_90_90_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_90_90.getD 1 []) (qR3_90_90.getD 2 0) = qR3_90_90.getD 1 0 := by decide +kernel

theorem stR3_90_90_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_90_90.getD 2 []) (qR3_90_90.getD 3 0) = qR3_90_90.getD 2 0 := by decide +kernel

theorem evL3_90_90 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_90_90 ++ LWL_90_90) 221549 = qL3_90_90.getD 0 0 := by
  have hlen : csL_90_90.length = 14 := by decide +kernel
  have hfl : csL_90_90.flatten = XZ_90_90 ++ LWL_90_90 := by decide +kernel
  have hq : qL3_90_90.getD 14 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_90_90 (fun k => qL3_90_90.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_90_90_0, stL3_90_90_1, stL3_90_90_2, stL3_90_90_3, stL3_90_90_4, stL3_90_90_5, stL3_90_90_6, stL3_90_90_7, stL3_90_90_8, stL3_90_90_9, stL3_90_90_10, stL3_90_90_11, stL3_90_90_12, stL3_90_90_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_90_90 : apF (letN CFSG.KD.Fi24Net.NW) (G_90_90 ++ XZ_90_90) 221549 = qR3_90_90.getD 0 0 := by
  have hlen : csR_90_90.length = 3 := by decide +kernel
  have hfl : csR_90_90.flatten = G_90_90 ++ XZ_90_90 := by decide +kernel
  have hq : qR3_90_90.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_90_90 (fun k => qR3_90_90.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_90_90_0, stR3_90_90_1, stR3_90_90_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_90_90 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_90_90 ++ LWL_90_90) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_90_90 ++ XZ_90_90) 221549 := by
  rw [evL3_90_90, evR3_90_90]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
