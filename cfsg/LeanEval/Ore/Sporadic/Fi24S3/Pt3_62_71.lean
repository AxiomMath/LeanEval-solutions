module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_62_71
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_62_71_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 0 []) (qL3_62_71.getD 1 0) = qL3_62_71.getD 0 0 := by decide +kernel

theorem stL3_62_71_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 1 []) (qL3_62_71.getD 2 0) = qL3_62_71.getD 1 0 := by decide +kernel

theorem stL3_62_71_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 2 []) (qL3_62_71.getD 3 0) = qL3_62_71.getD 2 0 := by decide +kernel

theorem stL3_62_71_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 3 []) (qL3_62_71.getD 4 0) = qL3_62_71.getD 3 0 := by decide +kernel

theorem stL3_62_71_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 4 []) (qL3_62_71.getD 5 0) = qL3_62_71.getD 4 0 := by decide +kernel

theorem stL3_62_71_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 5 []) (qL3_62_71.getD 6 0) = qL3_62_71.getD 5 0 := by decide +kernel

theorem stL3_62_71_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 6 []) (qL3_62_71.getD 7 0) = qL3_62_71.getD 6 0 := by decide +kernel

theorem stL3_62_71_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 7 []) (qL3_62_71.getD 8 0) = qL3_62_71.getD 7 0 := by decide +kernel

theorem stL3_62_71_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 8 []) (qL3_62_71.getD 9 0) = qL3_62_71.getD 8 0 := by decide +kernel

theorem stL3_62_71_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 9 []) (qL3_62_71.getD 10 0) = qL3_62_71.getD 9 0 := by decide +kernel

theorem stL3_62_71_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 10 []) (qL3_62_71.getD 11 0) = qL3_62_71.getD 10 0 := by decide +kernel

theorem stL3_62_71_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 11 []) (qL3_62_71.getD 12 0) = qL3_62_71.getD 11 0 := by decide +kernel

theorem stL3_62_71_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_62_71.getD 12 []) (qL3_62_71.getD 13 0) = qL3_62_71.getD 12 0 := by decide +kernel

theorem stR3_62_71_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_62_71.getD 0 []) (qR3_62_71.getD 1 0) = qR3_62_71.getD 0 0 := by decide +kernel

theorem stR3_62_71_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_62_71.getD 1 []) (qR3_62_71.getD 2 0) = qR3_62_71.getD 1 0 := by decide +kernel

theorem stR3_62_71_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_62_71.getD 2 []) (qR3_62_71.getD 3 0) = qR3_62_71.getD 2 0 := by decide +kernel

theorem stR3_62_71_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_62_71.getD 3 []) (qR3_62_71.getD 4 0) = qR3_62_71.getD 3 0 := by decide +kernel

theorem evL3_62_71 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_62_71 ++ LWL_62_71) 221549 = qL3_62_71.getD 0 0 := by
  have hlen : csL_62_71.length = 13 := by decide +kernel
  have hfl : csL_62_71.flatten = XZ_62_71 ++ LWL_62_71 := by decide +kernel
  have hq : qL3_62_71.getD 13 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_62_71 (fun k => qL3_62_71.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_62_71_0, stL3_62_71_1, stL3_62_71_2, stL3_62_71_3, stL3_62_71_4, stL3_62_71_5, stL3_62_71_6, stL3_62_71_7, stL3_62_71_8, stL3_62_71_9, stL3_62_71_10, stL3_62_71_11, stL3_62_71_12])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_62_71 : apF (letN CFSG.KD.Fi24Net.NW) (G_62_71 ++ XZ_62_71) 221549 = qR3_62_71.getD 0 0 := by
  have hlen : csR_62_71.length = 4 := by decide +kernel
  have hfl : csR_62_71.flatten = G_62_71 ++ XZ_62_71 := by decide +kernel
  have hq : qR3_62_71.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_62_71 (fun k => qR3_62_71.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_62_71_0, stR3_62_71_1, stR3_62_71_2, stR3_62_71_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_62_71 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_62_71 ++ LWL_62_71) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_62_71 ++ XZ_62_71) 221549 := by
  rw [evL3_62_71, evR3_62_71]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
