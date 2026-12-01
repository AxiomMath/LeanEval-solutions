module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_66_74
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_66_74_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 0 []) (qL5_66_74.getD 1 0) = qL5_66_74.getD 0 0 := by decide +kernel

theorem stL5_66_74_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 1 []) (qL5_66_74.getD 2 0) = qL5_66_74.getD 1 0 := by decide +kernel

theorem stL5_66_74_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 2 []) (qL5_66_74.getD 3 0) = qL5_66_74.getD 2 0 := by decide +kernel

theorem stL5_66_74_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 3 []) (qL5_66_74.getD 4 0) = qL5_66_74.getD 3 0 := by decide +kernel

theorem stL5_66_74_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 4 []) (qL5_66_74.getD 5 0) = qL5_66_74.getD 4 0 := by decide +kernel

theorem stL5_66_74_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 5 []) (qL5_66_74.getD 6 0) = qL5_66_74.getD 5 0 := by decide +kernel

theorem stL5_66_74_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 6 []) (qL5_66_74.getD 7 0) = qL5_66_74.getD 6 0 := by decide +kernel

theorem stL5_66_74_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 7 []) (qL5_66_74.getD 8 0) = qL5_66_74.getD 7 0 := by decide +kernel

theorem stL5_66_74_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 8 []) (qL5_66_74.getD 9 0) = qL5_66_74.getD 8 0 := by decide +kernel

theorem stL5_66_74_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 9 []) (qL5_66_74.getD 10 0) = qL5_66_74.getD 9 0 := by decide +kernel

theorem stL5_66_74_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 10 []) (qL5_66_74.getD 11 0) = qL5_66_74.getD 10 0 := by decide +kernel

theorem stL5_66_74_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 11 []) (qL5_66_74.getD 12 0) = qL5_66_74.getD 11 0 := by decide +kernel

theorem stL5_66_74_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 12 []) (qL5_66_74.getD 13 0) = qL5_66_74.getD 12 0 := by decide +kernel

theorem stL5_66_74_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 13 []) (qL5_66_74.getD 14 0) = qL5_66_74.getD 13 0 := by decide +kernel

theorem stL5_66_74_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 14 []) (qL5_66_74.getD 15 0) = qL5_66_74.getD 14 0 := by decide +kernel

theorem stL5_66_74_15 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 15 []) (qL5_66_74.getD 16 0) = qL5_66_74.getD 15 0 := by decide +kernel

theorem stL5_66_74_16 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 16 []) (qL5_66_74.getD 17 0) = qL5_66_74.getD 16 0 := by decide +kernel

theorem stL5_66_74_17 : apF (letN CFSG.KD.Fi24Net.NW) (csL_66_74.getD 17 []) (qL5_66_74.getD 18 0) = qL5_66_74.getD 17 0 := by decide +kernel

theorem stR5_66_74_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_74.getD 0 []) (qR5_66_74.getD 1 0) = qR5_66_74.getD 0 0 := by decide +kernel

theorem stR5_66_74_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_66_74.getD 1 []) (qR5_66_74.getD 2 0) = qR5_66_74.getD 1 0 := by decide +kernel

theorem evL5_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_74 ++ LWL_66_74) 186844 = qL5_66_74.getD 0 0 := by
  have hlen : csL_66_74.length = 18 := by decide +kernel
  have hfl : csL_66_74.flatten = XZ_66_74 ++ LWL_66_74 := by decide +kernel
  have hq : qL5_66_74.getD 18 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_66_74 (fun k => qL5_66_74.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_66_74_0, stL5_66_74_1, stL5_66_74_2, stL5_66_74_3, stL5_66_74_4, stL5_66_74_5, stL5_66_74_6, stL5_66_74_7, stL5_66_74_8, stL5_66_74_9, stL5_66_74_10, stL5_66_74_11, stL5_66_74_12, stL5_66_74_13, stL5_66_74_14, stL5_66_74_15, stL5_66_74_16, stL5_66_74_17])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (G_66_74 ++ XZ_66_74) 186844 = qR5_66_74.getD 0 0 := by
  have hlen : csR_66_74.length = 2 := by decide +kernel
  have hfl : csR_66_74.flatten = G_66_74 ++ XZ_66_74 := by decide +kernel
  have hq : qR5_66_74.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_66_74 (fun k => qR5_66_74.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_66_74_0, stR5_66_74_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_66_74 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_66_74 ++ LWL_66_74) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_66_74 ++ XZ_66_74) 186844 := by
  rw [evL5_66_74, evR5_66_74]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
