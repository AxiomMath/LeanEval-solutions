module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_42_53
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_42_53_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 0 []) (qL3_42_53.getD 1 0) = qL3_42_53.getD 0 0 := by decide +kernel

theorem stL3_42_53_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 1 []) (qL3_42_53.getD 2 0) = qL3_42_53.getD 1 0 := by decide +kernel

theorem stL3_42_53_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 2 []) (qL3_42_53.getD 3 0) = qL3_42_53.getD 2 0 := by decide +kernel

theorem stL3_42_53_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 3 []) (qL3_42_53.getD 4 0) = qL3_42_53.getD 3 0 := by decide +kernel

theorem stL3_42_53_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 4 []) (qL3_42_53.getD 5 0) = qL3_42_53.getD 4 0 := by decide +kernel

theorem stL3_42_53_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 5 []) (qL3_42_53.getD 6 0) = qL3_42_53.getD 5 0 := by decide +kernel

theorem stL3_42_53_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 6 []) (qL3_42_53.getD 7 0) = qL3_42_53.getD 6 0 := by decide +kernel

theorem stL3_42_53_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 7 []) (qL3_42_53.getD 8 0) = qL3_42_53.getD 7 0 := by decide +kernel

theorem stL3_42_53_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 8 []) (qL3_42_53.getD 9 0) = qL3_42_53.getD 8 0 := by decide +kernel

theorem stL3_42_53_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 9 []) (qL3_42_53.getD 10 0) = qL3_42_53.getD 9 0 := by decide +kernel

theorem stL3_42_53_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 10 []) (qL3_42_53.getD 11 0) = qL3_42_53.getD 10 0 := by decide +kernel

theorem stL3_42_53_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 11 []) (qL3_42_53.getD 12 0) = qL3_42_53.getD 11 0 := by decide +kernel

theorem stL3_42_53_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 12 []) (qL3_42_53.getD 13 0) = qL3_42_53.getD 12 0 := by decide +kernel

theorem stL3_42_53_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 13 []) (qL3_42_53.getD 14 0) = qL3_42_53.getD 13 0 := by decide +kernel

theorem stL3_42_53_14 : apF (letN CFSG.KD.Fi24Net.NW) (csL_42_53.getD 14 []) (qL3_42_53.getD 15 0) = qL3_42_53.getD 14 0 := by decide +kernel

theorem stR3_42_53_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 0 []) (qR3_42_53.getD 1 0) = qR3_42_53.getD 0 0 := by decide +kernel

theorem stR3_42_53_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 1 []) (qR3_42_53.getD 2 0) = qR3_42_53.getD 1 0 := by decide +kernel

theorem stR3_42_53_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_42_53.getD 2 []) (qR3_42_53.getD 3 0) = qR3_42_53.getD 2 0 := by decide +kernel

theorem evL3_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_42_53 ++ LWL_42_53) 221549 = qL3_42_53.getD 0 0 := by
  have hlen : csL_42_53.length = 15 := by decide +kernel
  have hfl : csL_42_53.flatten = XZ_42_53 ++ LWL_42_53 := by decide +kernel
  have hq : qL3_42_53.getD 15 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_42_53 (fun k => qL3_42_53.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_42_53_0, stL3_42_53_1, stL3_42_53_2, stL3_42_53_3, stL3_42_53_4, stL3_42_53_5, stL3_42_53_6, stL3_42_53_7, stL3_42_53_8, stL3_42_53_9, stL3_42_53_10, stL3_42_53_11, stL3_42_53_12, stL3_42_53_13, stL3_42_53_14])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (G_42_53 ++ XZ_42_53) 221549 = qR3_42_53.getD 0 0 := by
  have hlen : csR_42_53.length = 3 := by decide +kernel
  have hfl : csR_42_53.flatten = G_42_53 ++ XZ_42_53 := by decide +kernel
  have hq : qR3_42_53.getD 3 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_42_53 (fun k => qR3_42_53.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_42_53_0, stR3_42_53_1, stR3_42_53_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_42_53 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_42_53 ++ LWL_42_53) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_42_53 ++ XZ_42_53) 221549 := by
  rw [evL3_42_53, evR3_42_53]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
