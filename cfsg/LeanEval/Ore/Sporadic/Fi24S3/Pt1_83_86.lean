module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_83_86
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_83_86_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 0 []) (qL1_83_86.getD 1 0) = qL1_83_86.getD 0 0 := by decide +kernel

theorem stL1_83_86_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 1 []) (qL1_83_86.getD 2 0) = qL1_83_86.getD 1 0 := by decide +kernel

theorem stL1_83_86_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 2 []) (qL1_83_86.getD 3 0) = qL1_83_86.getD 2 0 := by decide +kernel

theorem stL1_83_86_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 3 []) (qL1_83_86.getD 4 0) = qL1_83_86.getD 3 0 := by decide +kernel

theorem stL1_83_86_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 4 []) (qL1_83_86.getD 5 0) = qL1_83_86.getD 4 0 := by decide +kernel

theorem stL1_83_86_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 5 []) (qL1_83_86.getD 6 0) = qL1_83_86.getD 5 0 := by decide +kernel

theorem stL1_83_86_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 6 []) (qL1_83_86.getD 7 0) = qL1_83_86.getD 6 0 := by decide +kernel

theorem stL1_83_86_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 7 []) (qL1_83_86.getD 8 0) = qL1_83_86.getD 7 0 := by decide +kernel

theorem stL1_83_86_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 8 []) (qL1_83_86.getD 9 0) = qL1_83_86.getD 8 0 := by decide +kernel

theorem stL1_83_86_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 9 []) (qL1_83_86.getD 10 0) = qL1_83_86.getD 9 0 := by decide +kernel

theorem stL1_83_86_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 10 []) (qL1_83_86.getD 11 0) = qL1_83_86.getD 10 0 := by decide +kernel

theorem stL1_83_86_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 11 []) (qL1_83_86.getD 12 0) = qL1_83_86.getD 11 0 := by decide +kernel

theorem stL1_83_86_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 12 []) (qL1_83_86.getD 13 0) = qL1_83_86.getD 12 0 := by decide +kernel

theorem stL1_83_86_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 13 []) (qL1_83_86.getD 14 0) = qL1_83_86.getD 13 0 := by decide +kernel

theorem stL1_83_86_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_83_86.getD 14 []) (qL1_83_86.getD 15 0) = qL1_83_86.getD 14 0 := by decide +kernel

theorem stR1_83_86_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 0 []) (qR1_83_86.getD 1 0) = qR1_83_86.getD 0 0 := by decide +kernel

theorem stR1_83_86_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 1 []) (qR1_83_86.getD 2 0) = qR1_83_86.getD 1 0 := by decide +kernel

theorem stR1_83_86_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_83_86.getD 2 []) (qR1_83_86.getD 3 0) = qR1_83_86.getD 2 0 := by decide +kernel

theorem evL1_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_83_86 ++ LWL_83_86) 305530 = qL1_83_86.getD 0 0 := by
  have hlen : csL_83_86.length = 15 := by decide +kernel
  have hfl : csL_83_86.flatten = XZ_83_86 ++ LWL_83_86 := by decide +kernel
  have hq : qL1_83_86.getD 15 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_83_86 (fun k => qL1_83_86.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_83_86_0, stL1_83_86_1, stL1_83_86_2, stL1_83_86_3, stL1_83_86_4, stL1_83_86_5, stL1_83_86_6, stL1_83_86_7, stL1_83_86_8, stL1_83_86_9, stL1_83_86_10, stL1_83_86_11, stL1_83_86_12, stL1_83_86_13, stL1_83_86_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (G_83_86 ++ XZ_83_86) 305530 = qR1_83_86.getD 0 0 := by
  have hlen : csR_83_86.length = 3 := by decide +kernel
  have hfl : csR_83_86.flatten = G_83_86 ++ XZ_83_86 := by decide +kernel
  have hq : qR1_83_86.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_83_86 (fun k => qR1_83_86.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_83_86_0, stR1_83_86_1, stR1_83_86_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_83_86 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_83_86 ++ LWL_83_86) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_83_86 ++ XZ_83_86) 305530 := by
  rw [evL1_83_86, evR1_83_86]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
