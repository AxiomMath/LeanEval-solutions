module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_102_96
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 0 []) (qL1_102_96.getD 1 0) = qL1_102_96.getD 0 0 := by decide +kernel

theorem stL1_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 1 []) (qL1_102_96.getD 2 0) = qL1_102_96.getD 1 0 := by decide +kernel

theorem stL1_102_96_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 2 []) (qL1_102_96.getD 3 0) = qL1_102_96.getD 2 0 := by decide +kernel

theorem stL1_102_96_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 3 []) (qL1_102_96.getD 4 0) = qL1_102_96.getD 3 0 := by decide +kernel

theorem stL1_102_96_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 4 []) (qL1_102_96.getD 5 0) = qL1_102_96.getD 4 0 := by decide +kernel

theorem stL1_102_96_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 5 []) (qL1_102_96.getD 6 0) = qL1_102_96.getD 5 0 := by decide +kernel

theorem stL1_102_96_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 6 []) (qL1_102_96.getD 7 0) = qL1_102_96.getD 6 0 := by decide +kernel

theorem stL1_102_96_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 7 []) (qL1_102_96.getD 8 0) = qL1_102_96.getD 7 0 := by decide +kernel

theorem stL1_102_96_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 8 []) (qL1_102_96.getD 9 0) = qL1_102_96.getD 8 0 := by decide +kernel

theorem stL1_102_96_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 9 []) (qL1_102_96.getD 10 0) = qL1_102_96.getD 9 0 := by decide +kernel

theorem stL1_102_96_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 10 []) (qL1_102_96.getD 11 0) = qL1_102_96.getD 10 0 := by decide +kernel

theorem stL1_102_96_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 11 []) (qL1_102_96.getD 12 0) = qL1_102_96.getD 11 0 := by decide +kernel

theorem stL1_102_96_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 12 []) (qL1_102_96.getD 13 0) = qL1_102_96.getD 12 0 := by decide +kernel

theorem stR1_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 0 []) (qR1_102_96.getD 1 0) = qR1_102_96.getD 0 0 := by decide +kernel

theorem stR1_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 1 []) (qR1_102_96.getD 2 0) = qR1_102_96.getD 1 0 := by decide +kernel

theorem evL1_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 305530 = qL1_102_96.getD 0 0 := by
  have hlen : csL_102_96.length = 13 := by decide +kernel
  have hfl : csL_102_96.flatten = XZ_102_96 ++ LWL_102_96 := by decide +kernel
  have hq : qL1_102_96.getD 13 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_102_96 (fun k => qL1_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_102_96_0, stL1_102_96_1, stL1_102_96_2, stL1_102_96_3, stL1_102_96_4, stL1_102_96_5, stL1_102_96_6, stL1_102_96_7, stL1_102_96_8, stL1_102_96_9, stL1_102_96_10, stL1_102_96_11, stL1_102_96_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 305530 = qR1_102_96.getD 0 0 := by
  have hlen : csR_102_96.length = 2 := by decide +kernel
  have hfl : csR_102_96.flatten = G_102_96 ++ XZ_102_96 := by decide +kernel
  have hq : qR1_102_96.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_102_96 (fun k => qR1_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_102_96_0, stR1_102_96_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 305530 := by
  rw [evL1_102_96, evR1_102_96]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
