module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_42_53
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_42_53_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 0 []) (qL5_42_53.getD 1 0) = qL5_42_53.getD 0 0 := by decide +kernel

theorem stL5_42_53_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 1 []) (qL5_42_53.getD 2 0) = qL5_42_53.getD 1 0 := by decide +kernel

theorem stL5_42_53_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 2 []) (qL5_42_53.getD 3 0) = qL5_42_53.getD 2 0 := by decide +kernel

theorem stL5_42_53_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 3 []) (qL5_42_53.getD 4 0) = qL5_42_53.getD 3 0 := by decide +kernel

theorem stL5_42_53_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 4 []) (qL5_42_53.getD 5 0) = qL5_42_53.getD 4 0 := by decide +kernel

theorem stL5_42_53_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 5 []) (qL5_42_53.getD 6 0) = qL5_42_53.getD 5 0 := by decide +kernel

theorem stL5_42_53_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 6 []) (qL5_42_53.getD 7 0) = qL5_42_53.getD 6 0 := by decide +kernel

theorem stL5_42_53_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 7 []) (qL5_42_53.getD 8 0) = qL5_42_53.getD 7 0 := by decide +kernel

theorem stL5_42_53_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 8 []) (qL5_42_53.getD 9 0) = qL5_42_53.getD 8 0 := by decide +kernel

theorem stL5_42_53_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 9 []) (qL5_42_53.getD 10 0) = qL5_42_53.getD 9 0 := by decide +kernel

theorem stL5_42_53_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 10 []) (qL5_42_53.getD 11 0) = qL5_42_53.getD 10 0 := by decide +kernel

theorem stL5_42_53_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 11 []) (qL5_42_53.getD 12 0) = qL5_42_53.getD 11 0 := by decide +kernel

theorem stL5_42_53_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 12 []) (qL5_42_53.getD 13 0) = qL5_42_53.getD 12 0 := by decide +kernel

theorem stL5_42_53_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 13 []) (qL5_42_53.getD 14 0) = qL5_42_53.getD 13 0 := by decide +kernel

theorem stL5_42_53_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 14 []) (qL5_42_53.getD 15 0) = qL5_42_53.getD 14 0 := by decide +kernel

theorem stR5_42_53_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 0 []) (qR5_42_53.getD 1 0) = qR5_42_53.getD 0 0 := by decide +kernel

theorem stR5_42_53_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 1 []) (qR5_42_53.getD 2 0) = qR5_42_53.getD 1 0 := by decide +kernel

theorem stR5_42_53_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 2 []) (qR5_42_53.getD 3 0) = qR5_42_53.getD 2 0 := by decide +kernel

theorem evL5_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_42_53 ++ LWL_42_53) 186844 = qL5_42_53.getD 0 0 := by
  have hlen : csL_42_53.length = 15 := by decide +kernel
  have hfl : csL_42_53.flatten = XZ_42_53 ++ LWL_42_53 := by decide +kernel
  have hq : qL5_42_53.getD 15 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_42_53 (fun k => qL5_42_53.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_42_53_0, stL5_42_53_1, stL5_42_53_2, stL5_42_53_3, stL5_42_53_4, stL5_42_53_5, stL5_42_53_6, stL5_42_53_7, stL5_42_53_8, stL5_42_53_9, stL5_42_53_10, stL5_42_53_11, stL5_42_53_12, stL5_42_53_13, stL5_42_53_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (G_42_53 ++ XZ_42_53) 186844 = qR5_42_53.getD 0 0 := by
  have hlen : csR_42_53.length = 3 := by decide +kernel
  have hfl : csR_42_53.flatten = G_42_53 ++ XZ_42_53 := by decide +kernel
  have hq : qR5_42_53.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_42_53 (fun k => qR5_42_53.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_42_53_0, stR5_42_53_1, stR5_42_53_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_42_53 ++ LWL_42_53) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_42_53 ++ XZ_42_53) 186844 := by
  rw [evL5_42_53, evR5_42_53]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
