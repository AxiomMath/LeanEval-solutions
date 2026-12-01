module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_53_60
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_53_60_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 0 []) (qL3_53_60.getD 1 0) = qL3_53_60.getD 0 0 := by decide +kernel

theorem stL3_53_60_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 1 []) (qL3_53_60.getD 2 0) = qL3_53_60.getD 1 0 := by decide +kernel

theorem stL3_53_60_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 2 []) (qL3_53_60.getD 3 0) = qL3_53_60.getD 2 0 := by decide +kernel

theorem stL3_53_60_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 3 []) (qL3_53_60.getD 4 0) = qL3_53_60.getD 3 0 := by decide +kernel

theorem stL3_53_60_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 4 []) (qL3_53_60.getD 5 0) = qL3_53_60.getD 4 0 := by decide +kernel

theorem stL3_53_60_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 5 []) (qL3_53_60.getD 6 0) = qL3_53_60.getD 5 0 := by decide +kernel

theorem stL3_53_60_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 6 []) (qL3_53_60.getD 7 0) = qL3_53_60.getD 6 0 := by decide +kernel

theorem stL3_53_60_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 7 []) (qL3_53_60.getD 8 0) = qL3_53_60.getD 7 0 := by decide +kernel

theorem stR3_53_60_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 0 []) (qR3_53_60.getD 1 0) = qR3_53_60.getD 0 0 := by decide +kernel

theorem stR3_53_60_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 1 []) (qR3_53_60.getD 2 0) = qR3_53_60.getD 1 0 := by decide +kernel

theorem stR3_53_60_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 2 []) (qR3_53_60.getD 3 0) = qR3_53_60.getD 2 0 := by decide +kernel

theorem stR3_53_60_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 3 []) (qR3_53_60.getD 4 0) = qR3_53_60.getD 3 0 := by decide +kernel

theorem evL3_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_53_60 ++ LWL_53_60) 221549 = qL3_53_60.getD 0 0 := by
  have hlen : csL_53_60.length = 8 := by decide +kernel
  have hfl : csL_53_60.flatten = XZ_53_60 ++ LWL_53_60 := by decide +kernel
  have hq : qL3_53_60.getD 8 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_53_60 (fun k => qL3_53_60.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_53_60_0, stL3_53_60_1, stL3_53_60_2, stL3_53_60_3, stL3_53_60_4, stL3_53_60_5, stL3_53_60_6, stL3_53_60_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (G_53_60 ++ XZ_53_60) 221549 = qR3_53_60.getD 0 0 := by
  have hlen : csR_53_60.length = 4 := by decide +kernel
  have hfl : csR_53_60.flatten = G_53_60 ++ XZ_53_60 := by decide +kernel
  have hq : qR3_53_60.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_53_60 (fun k => qR3_53_60.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_53_60_0, stR3_53_60_1, stR3_53_60_2, stR3_53_60_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_53_60 ++ LWL_53_60) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_53_60 ++ XZ_53_60) 221549 := by
  rw [evL3_53_60, evR3_53_60]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
