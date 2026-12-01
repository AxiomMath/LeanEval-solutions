module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_102_96
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 0 []) (qL2_102_96.getD 1 0) = qL2_102_96.getD 0 0 := by decide +kernel

theorem stL2_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 1 []) (qL2_102_96.getD 2 0) = qL2_102_96.getD 1 0 := by decide +kernel

theorem stL2_102_96_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 2 []) (qL2_102_96.getD 3 0) = qL2_102_96.getD 2 0 := by decide +kernel

theorem stL2_102_96_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 3 []) (qL2_102_96.getD 4 0) = qL2_102_96.getD 3 0 := by decide +kernel

theorem stL2_102_96_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 4 []) (qL2_102_96.getD 5 0) = qL2_102_96.getD 4 0 := by decide +kernel

theorem stL2_102_96_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 5 []) (qL2_102_96.getD 6 0) = qL2_102_96.getD 5 0 := by decide +kernel

theorem stL2_102_96_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 6 []) (qL2_102_96.getD 7 0) = qL2_102_96.getD 6 0 := by decide +kernel

theorem stL2_102_96_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 7 []) (qL2_102_96.getD 8 0) = qL2_102_96.getD 7 0 := by decide +kernel

theorem stL2_102_96_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 8 []) (qL2_102_96.getD 9 0) = qL2_102_96.getD 8 0 := by decide +kernel

theorem stL2_102_96_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 9 []) (qL2_102_96.getD 10 0) = qL2_102_96.getD 9 0 := by decide +kernel

theorem stL2_102_96_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 10 []) (qL2_102_96.getD 11 0) = qL2_102_96.getD 10 0 := by decide +kernel

theorem stL2_102_96_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 11 []) (qL2_102_96.getD 12 0) = qL2_102_96.getD 11 0 := by decide +kernel

theorem stL2_102_96_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_102_96.getD 12 []) (qL2_102_96.getD 13 0) = qL2_102_96.getD 12 0 := by decide +kernel

theorem stR2_102_96_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 0 []) (qR2_102_96.getD 1 0) = qR2_102_96.getD 0 0 := by decide +kernel

theorem stR2_102_96_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_102_96.getD 1 []) (qR2_102_96.getD 2 0) = qR2_102_96.getD 1 0 := by decide +kernel

theorem evL2_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 5604 = qL2_102_96.getD 0 0 := by
  have hlen : csL_102_96.length = 13 := by decide +kernel
  have hfl : csL_102_96.flatten = XZ_102_96 ++ LWL_102_96 := by decide +kernel
  have hq : qL2_102_96.getD 13 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_102_96 (fun k => qL2_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_102_96_0, stL2_102_96_1, stL2_102_96_2, stL2_102_96_3, stL2_102_96_4, stL2_102_96_5, stL2_102_96_6, stL2_102_96_7, stL2_102_96_8, stL2_102_96_9, stL2_102_96_10, stL2_102_96_11, stL2_102_96_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 5604 = qR2_102_96.getD 0 0 := by
  have hlen : csR_102_96.length = 2 := by decide +kernel
  have hfl : csR_102_96.flatten = G_102_96 ++ XZ_102_96 := by decide +kernel
  have hq : qR2_102_96.getD 2 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_102_96 (fun k => qR2_102_96.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_102_96_0, stR2_102_96_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_102_96 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_102_96 ++ LWL_102_96) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_102_96 ++ XZ_102_96) 5604 := by
  rw [evL2_102_96, evR2_102_96]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
