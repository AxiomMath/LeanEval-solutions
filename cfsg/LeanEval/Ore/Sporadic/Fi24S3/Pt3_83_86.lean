module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_83_86
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_83_86_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 0 []) (qL3_83_86.getD 1 0) = qL3_83_86.getD 0 0 := by decide +kernel

theorem stL3_83_86_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 1 []) (qL3_83_86.getD 2 0) = qL3_83_86.getD 1 0 := by decide +kernel

theorem stL3_83_86_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 2 []) (qL3_83_86.getD 3 0) = qL3_83_86.getD 2 0 := by decide +kernel

theorem stL3_83_86_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 3 []) (qL3_83_86.getD 4 0) = qL3_83_86.getD 3 0 := by decide +kernel

theorem stL3_83_86_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 4 []) (qL3_83_86.getD 5 0) = qL3_83_86.getD 4 0 := by decide +kernel

theorem stL3_83_86_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 5 []) (qL3_83_86.getD 6 0) = qL3_83_86.getD 5 0 := by decide +kernel

theorem stL3_83_86_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 6 []) (qL3_83_86.getD 7 0) = qL3_83_86.getD 6 0 := by decide +kernel

theorem stL3_83_86_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 7 []) (qL3_83_86.getD 8 0) = qL3_83_86.getD 7 0 := by decide +kernel

theorem stL3_83_86_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 8 []) (qL3_83_86.getD 9 0) = qL3_83_86.getD 8 0 := by decide +kernel

theorem stL3_83_86_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 9 []) (qL3_83_86.getD 10 0) = qL3_83_86.getD 9 0 := by decide +kernel

theorem stL3_83_86_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 10 []) (qL3_83_86.getD 11 0) = qL3_83_86.getD 10 0 := by decide +kernel

theorem stL3_83_86_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 11 []) (qL3_83_86.getD 12 0) = qL3_83_86.getD 11 0 := by decide +kernel

theorem stL3_83_86_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 12 []) (qL3_83_86.getD 13 0) = qL3_83_86.getD 12 0 := by decide +kernel

theorem stL3_83_86_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 13 []) (qL3_83_86.getD 14 0) = qL3_83_86.getD 13 0 := by decide +kernel

theorem stL3_83_86_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 14 []) (qL3_83_86.getD 15 0) = qL3_83_86.getD 14 0 := by decide +kernel

theorem stR3_83_86_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 0 []) (qR3_83_86.getD 1 0) = qR3_83_86.getD 0 0 := by decide +kernel

theorem stR3_83_86_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 1 []) (qR3_83_86.getD 2 0) = qR3_83_86.getD 1 0 := by decide +kernel

theorem stR3_83_86_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 2 []) (qR3_83_86.getD 3 0) = qR3_83_86.getD 2 0 := by decide +kernel

theorem evL3_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_83_86 ++ LWL_83_86) 221549 = qL3_83_86.getD 0 0 := by
  have hlen : csL_83_86.length = 15 := by decide +kernel
  have hfl : csL_83_86.flatten = XZ_83_86 ++ LWL_83_86 := by decide +kernel
  have hq : qL3_83_86.getD 15 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_83_86 (fun k => qL3_83_86.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_83_86_0, stL3_83_86_1, stL3_83_86_2, stL3_83_86_3, stL3_83_86_4, stL3_83_86_5, stL3_83_86_6, stL3_83_86_7, stL3_83_86_8, stL3_83_86_9, stL3_83_86_10, stL3_83_86_11, stL3_83_86_12, stL3_83_86_13, stL3_83_86_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (G_83_86 ++ XZ_83_86) 221549 = qR3_83_86.getD 0 0 := by
  have hlen : csR_83_86.length = 3 := by decide +kernel
  have hfl : csR_83_86.flatten = G_83_86 ++ XZ_83_86 := by decide +kernel
  have hq : qR3_83_86.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_83_86 (fun k => qR3_83_86.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_83_86_0, stR3_83_86_1, stR3_83_86_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_83_86 ++ LWL_83_86) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_83_86 ++ XZ_83_86) 221549 := by
  rw [evL3_83_86, evR3_83_86]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
