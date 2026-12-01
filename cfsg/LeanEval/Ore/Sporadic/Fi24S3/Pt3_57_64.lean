module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_57_64
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_57_64_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 0 []) (qL3_57_64.getD 1 0) = qL3_57_64.getD 0 0 := by decide +kernel

theorem stL3_57_64_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 1 []) (qL3_57_64.getD 2 0) = qL3_57_64.getD 1 0 := by decide +kernel

theorem stL3_57_64_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 2 []) (qL3_57_64.getD 3 0) = qL3_57_64.getD 2 0 := by decide +kernel

theorem stL3_57_64_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 3 []) (qL3_57_64.getD 4 0) = qL3_57_64.getD 3 0 := by decide +kernel

theorem stL3_57_64_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 4 []) (qL3_57_64.getD 5 0) = qL3_57_64.getD 4 0 := by decide +kernel

theorem stL3_57_64_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 5 []) (qL3_57_64.getD 6 0) = qL3_57_64.getD 5 0 := by decide +kernel

theorem stL3_57_64_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 6 []) (qL3_57_64.getD 7 0) = qL3_57_64.getD 6 0 := by decide +kernel

theorem stL3_57_64_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 7 []) (qL3_57_64.getD 8 0) = qL3_57_64.getD 7 0 := by decide +kernel

theorem stL3_57_64_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 8 []) (qL3_57_64.getD 9 0) = qL3_57_64.getD 8 0 := by decide +kernel

theorem stL3_57_64_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 9 []) (qL3_57_64.getD 10 0) = qL3_57_64.getD 9 0 := by decide +kernel

theorem stL3_57_64_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 10 []) (qL3_57_64.getD 11 0) = qL3_57_64.getD 10 0 := by decide +kernel

theorem stR3_57_64_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 0 []) (qR3_57_64.getD 1 0) = qR3_57_64.getD 0 0 := by decide +kernel

theorem stR3_57_64_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 1 []) (qR3_57_64.getD 2 0) = qR3_57_64.getD 1 0 := by decide +kernel

theorem stR3_57_64_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 2 []) (qR3_57_64.getD 3 0) = qR3_57_64.getD 2 0 := by decide +kernel

theorem evL3_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_57_64 ++ LWL_57_64) 221549 = qL3_57_64.getD 0 0 := by
  have hlen : csL_57_64.length = 11 := by decide +kernel
  have hfl : csL_57_64.flatten = XZ_57_64 ++ LWL_57_64 := by decide +kernel
  have hq : qL3_57_64.getD 11 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_57_64 (fun k => qL3_57_64.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_57_64_0, stL3_57_64_1, stL3_57_64_2, stL3_57_64_3, stL3_57_64_4, stL3_57_64_5, stL3_57_64_6, stL3_57_64_7, stL3_57_64_8, stL3_57_64_9, stL3_57_64_10])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (G_57_64 ++ XZ_57_64) 221549 = qR3_57_64.getD 0 0 := by
  have hlen : csR_57_64.length = 3 := by decide +kernel
  have hfl : csR_57_64.flatten = G_57_64 ++ XZ_57_64 := by decide +kernel
  have hq : qR3_57_64.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_57_64 (fun k => qR3_57_64.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_57_64_0, stR3_57_64_1, stR3_57_64_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_57_64 ++ LWL_57_64) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_57_64 ++ XZ_57_64) 221549 := by
  rw [evL3_57_64, evR3_57_64]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
