module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_59_70
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_59_70_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 0 []) (qL3_59_70.getD 1 0) = qL3_59_70.getD 0 0 := by decide +kernel

theorem stL3_59_70_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 1 []) (qL3_59_70.getD 2 0) = qL3_59_70.getD 1 0 := by decide +kernel

theorem stL3_59_70_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 2 []) (qL3_59_70.getD 3 0) = qL3_59_70.getD 2 0 := by decide +kernel

theorem stL3_59_70_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 3 []) (qL3_59_70.getD 4 0) = qL3_59_70.getD 3 0 := by decide +kernel

theorem stL3_59_70_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 4 []) (qL3_59_70.getD 5 0) = qL3_59_70.getD 4 0 := by decide +kernel

theorem stL3_59_70_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 5 []) (qL3_59_70.getD 6 0) = qL3_59_70.getD 5 0 := by decide +kernel

theorem stL3_59_70_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 6 []) (qL3_59_70.getD 7 0) = qL3_59_70.getD 6 0 := by decide +kernel

theorem stL3_59_70_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 7 []) (qL3_59_70.getD 8 0) = qL3_59_70.getD 7 0 := by decide +kernel

theorem stL3_59_70_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 8 []) (qL3_59_70.getD 9 0) = qL3_59_70.getD 8 0 := by decide +kernel

theorem stL3_59_70_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 9 []) (qL3_59_70.getD 10 0) = qL3_59_70.getD 9 0 := by decide +kernel

theorem stL3_59_70_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 10 []) (qL3_59_70.getD 11 0) = qL3_59_70.getD 10 0 := by decide +kernel

theorem stL3_59_70_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 11 []) (qL3_59_70.getD 12 0) = qL3_59_70.getD 11 0 := by decide +kernel

theorem stL3_59_70_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 12 []) (qL3_59_70.getD 13 0) = qL3_59_70.getD 12 0 := by decide +kernel

theorem stL3_59_70_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_59_70.getD 13 []) (qL3_59_70.getD 14 0) = qL3_59_70.getD 13 0 := by decide +kernel

theorem stR3_59_70_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 0 []) (qR3_59_70.getD 1 0) = qR3_59_70.getD 0 0 := by decide +kernel

theorem stR3_59_70_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 1 []) (qR3_59_70.getD 2 0) = qR3_59_70.getD 1 0 := by decide +kernel

theorem stR3_59_70_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 2 []) (qR3_59_70.getD 3 0) = qR3_59_70.getD 2 0 := by decide +kernel

theorem stR3_59_70_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 3 []) (qR3_59_70.getD 4 0) = qR3_59_70.getD 3 0 := by decide +kernel

theorem stR3_59_70_4 : apF (letN CFSG.KD.Fi24Net.NW) (csR_59_70.getD 4 []) (qR3_59_70.getD 5 0) = qR3_59_70.getD 4 0 := by decide +kernel

theorem evL3_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_59_70 ++ LWL_59_70) 221549 = qL3_59_70.getD 0 0 := by
  have hlen : csL_59_70.length = 14 := by decide +kernel
  have hfl : csL_59_70.flatten = XZ_59_70 ++ LWL_59_70 := by decide +kernel
  have hq : qL3_59_70.getD 14 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_59_70 (fun k => qL3_59_70.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_59_70_0, stL3_59_70_1, stL3_59_70_2, stL3_59_70_3, stL3_59_70_4, stL3_59_70_5, stL3_59_70_6, stL3_59_70_7, stL3_59_70_8, stL3_59_70_9, stL3_59_70_10, stL3_59_70_11, stL3_59_70_12, stL3_59_70_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (G_59_70 ++ XZ_59_70) 221549 = qR3_59_70.getD 0 0 := by
  have hlen : csR_59_70.length = 5 := by decide +kernel
  have hfl : csR_59_70.flatten = G_59_70 ++ XZ_59_70 := by decide +kernel
  have hq : qR3_59_70.getD 5 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_59_70 (fun k => qR3_59_70.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_59_70_0, stR3_59_70_1, stR3_59_70_2, stR3_59_70_3, stR3_59_70_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_59_70 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_59_70 ++ LWL_59_70) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_59_70 ++ XZ_59_70) 221549 := by
  rw [evL3_59_70, evR3_59_70]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
