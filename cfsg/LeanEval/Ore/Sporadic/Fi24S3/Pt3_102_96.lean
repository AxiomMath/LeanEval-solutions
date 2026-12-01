module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_102_96
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 0 []) (qL3_102_96.getD 1 0) = qL3_102_96.getD 0 0 := by decide +kernel

theorem stL3_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 1 []) (qL3_102_96.getD 2 0) = qL3_102_96.getD 1 0 := by decide +kernel

theorem stL3_102_96_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 2 []) (qL3_102_96.getD 3 0) = qL3_102_96.getD 2 0 := by decide +kernel

theorem stL3_102_96_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 3 []) (qL3_102_96.getD 4 0) = qL3_102_96.getD 3 0 := by decide +kernel

theorem stL3_102_96_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 4 []) (qL3_102_96.getD 5 0) = qL3_102_96.getD 4 0 := by decide +kernel

theorem stL3_102_96_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 5 []) (qL3_102_96.getD 6 0) = qL3_102_96.getD 5 0 := by decide +kernel

theorem stL3_102_96_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 6 []) (qL3_102_96.getD 7 0) = qL3_102_96.getD 6 0 := by decide +kernel

theorem stL3_102_96_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 7 []) (qL3_102_96.getD 8 0) = qL3_102_96.getD 7 0 := by decide +kernel

theorem stL3_102_96_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 8 []) (qL3_102_96.getD 9 0) = qL3_102_96.getD 8 0 := by decide +kernel

theorem stL3_102_96_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 9 []) (qL3_102_96.getD 10 0) = qL3_102_96.getD 9 0 := by decide +kernel

theorem stL3_102_96_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 10 []) (qL3_102_96.getD 11 0) = qL3_102_96.getD 10 0 := by decide +kernel

theorem stL3_102_96_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 11 []) (qL3_102_96.getD 12 0) = qL3_102_96.getD 11 0 := by decide +kernel

theorem stL3_102_96_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 12 []) (qL3_102_96.getD 13 0) = qL3_102_96.getD 12 0 := by decide +kernel

theorem stR3_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 0 []) (qR3_102_96.getD 1 0) = qR3_102_96.getD 0 0 := by decide +kernel

theorem stR3_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 1 []) (qR3_102_96.getD 2 0) = qR3_102_96.getD 1 0 := by decide +kernel

theorem evL3_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 221549 = qL3_102_96.getD 0 0 := by
  have hlen : csL_102_96.length = 13 := by decide +kernel
  have hfl : csL_102_96.flatten = XZ_102_96 ++ LWL_102_96 := by decide +kernel
  have hq : qL3_102_96.getD 13 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_102_96 (fun k => qL3_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_102_96_0, stL3_102_96_1, stL3_102_96_2, stL3_102_96_3, stL3_102_96_4, stL3_102_96_5, stL3_102_96_6, stL3_102_96_7, stL3_102_96_8, stL3_102_96_9, stL3_102_96_10, stL3_102_96_11, stL3_102_96_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 221549 = qR3_102_96.getD 0 0 := by
  have hlen : csR_102_96.length = 2 := by decide +kernel
  have hfl : csR_102_96.flatten = G_102_96 ++ XZ_102_96 := by decide +kernel
  have hq : qR3_102_96.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_102_96 (fun k => qR3_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_102_96_0, stR3_102_96_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 221549 := by
  rw [evL3_102_96, evR3_102_96]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
