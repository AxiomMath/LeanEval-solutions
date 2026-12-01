module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_41_48
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_41_48_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 0 []) (qL3_41_48.getD 1 0) = qL3_41_48.getD 0 0 := by decide +kernel

theorem stL3_41_48_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 1 []) (qL3_41_48.getD 2 0) = qL3_41_48.getD 1 0 := by decide +kernel

theorem stL3_41_48_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 2 []) (qL3_41_48.getD 3 0) = qL3_41_48.getD 2 0 := by decide +kernel

theorem stL3_41_48_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 3 []) (qL3_41_48.getD 4 0) = qL3_41_48.getD 3 0 := by decide +kernel

theorem stL3_41_48_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 4 []) (qL3_41_48.getD 5 0) = qL3_41_48.getD 4 0 := by decide +kernel

theorem stL3_41_48_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 5 []) (qL3_41_48.getD 6 0) = qL3_41_48.getD 5 0 := by decide +kernel

theorem stL3_41_48_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 6 []) (qL3_41_48.getD 7 0) = qL3_41_48.getD 6 0 := by decide +kernel

theorem stL3_41_48_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 7 []) (qL3_41_48.getD 8 0) = qL3_41_48.getD 7 0 := by decide +kernel

theorem stL3_41_48_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 8 []) (qL3_41_48.getD 9 0) = qL3_41_48.getD 8 0 := by decide +kernel

theorem stL3_41_48_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 9 []) (qL3_41_48.getD 10 0) = qL3_41_48.getD 9 0 := by decide +kernel

theorem stL3_41_48_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 10 []) (qL3_41_48.getD 11 0) = qL3_41_48.getD 10 0 := by decide +kernel

theorem stL3_41_48_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 11 []) (qL3_41_48.getD 12 0) = qL3_41_48.getD 11 0 := by decide +kernel

theorem stL3_41_48_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_41_48.getD 12 []) (qL3_41_48.getD 13 0) = qL3_41_48.getD 12 0 := by decide +kernel

theorem stR3_41_48_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_41_48.getD 0 []) (qR3_41_48.getD 1 0) = qR3_41_48.getD 0 0 := by decide +kernel

theorem stR3_41_48_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_41_48.getD 1 []) (qR3_41_48.getD 2 0) = qR3_41_48.getD 1 0 := by decide +kernel

theorem stR3_41_48_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_41_48.getD 2 []) (qR3_41_48.getD 3 0) = qR3_41_48.getD 2 0 := by decide +kernel

theorem stR3_41_48_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_41_48.getD 3 []) (qR3_41_48.getD 4 0) = qR3_41_48.getD 3 0 := by decide +kernel

theorem evL3_41_48 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_41_48 ++ LWL_41_48) 221549 = qL3_41_48.getD 0 0 := by
  have hlen : csL_41_48.length = 13 := by decide +kernel
  have hfl : csL_41_48.flatten = XZ_41_48 ++ LWL_41_48 := by decide +kernel
  have hq : qL3_41_48.getD 13 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_41_48 (fun k => qL3_41_48.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_41_48_0, stL3_41_48_1, stL3_41_48_2, stL3_41_48_3, stL3_41_48_4, stL3_41_48_5, stL3_41_48_6, stL3_41_48_7, stL3_41_48_8, stL3_41_48_9, stL3_41_48_10, stL3_41_48_11, stL3_41_48_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_41_48 : apF (letN CFSG.KD.Fi24Net.NW) (G_41_48 ++ XZ_41_48) 221549 = qR3_41_48.getD 0 0 := by
  have hlen : csR_41_48.length = 4 := by decide +kernel
  have hfl : csR_41_48.flatten = G_41_48 ++ XZ_41_48 := by decide +kernel
  have hq : qR3_41_48.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_41_48 (fun k => qR3_41_48.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_41_48_0, stR3_41_48_1, stR3_41_48_2, stR3_41_48_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_41_48 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_41_48 ++ LWL_41_48) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_41_48 ++ XZ_41_48) 221549 := by
  rw [evL3_41_48, evR3_41_48]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
