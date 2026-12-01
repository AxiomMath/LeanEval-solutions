module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_53_60
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_53_60_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 0 []) (qL1_53_60.getD 1 0) = qL1_53_60.getD 0 0 := by decide +kernel

theorem stL1_53_60_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 1 []) (qL1_53_60.getD 2 0) = qL1_53_60.getD 1 0 := by decide +kernel

theorem stL1_53_60_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 2 []) (qL1_53_60.getD 3 0) = qL1_53_60.getD 2 0 := by decide +kernel

theorem stL1_53_60_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 3 []) (qL1_53_60.getD 4 0) = qL1_53_60.getD 3 0 := by decide +kernel

theorem stL1_53_60_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 4 []) (qL1_53_60.getD 5 0) = qL1_53_60.getD 4 0 := by decide +kernel

theorem stL1_53_60_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 5 []) (qL1_53_60.getD 6 0) = qL1_53_60.getD 5 0 := by decide +kernel

theorem stL1_53_60_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 6 []) (qL1_53_60.getD 7 0) = qL1_53_60.getD 6 0 := by decide +kernel

theorem stL1_53_60_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_53_60.getD 7 []) (qL1_53_60.getD 8 0) = qL1_53_60.getD 7 0 := by decide +kernel

theorem stR1_53_60_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 0 []) (qR1_53_60.getD 1 0) = qR1_53_60.getD 0 0 := by decide +kernel

theorem stR1_53_60_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 1 []) (qR1_53_60.getD 2 0) = qR1_53_60.getD 1 0 := by decide +kernel

theorem stR1_53_60_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 2 []) (qR1_53_60.getD 3 0) = qR1_53_60.getD 2 0 := by decide +kernel

theorem stR1_53_60_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_53_60.getD 3 []) (qR1_53_60.getD 4 0) = qR1_53_60.getD 3 0 := by decide +kernel

theorem evL1_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_53_60 ++ LWL_53_60) 305530 = qL1_53_60.getD 0 0 := by
  have hlen : csL_53_60.length = 8 := by decide +kernel
  have hfl : csL_53_60.flatten = XZ_53_60 ++ LWL_53_60 := by decide +kernel
  have hq : qL1_53_60.getD 8 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_53_60 (fun k => qL1_53_60.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_53_60_0, stL1_53_60_1, stL1_53_60_2, stL1_53_60_3, stL1_53_60_4, stL1_53_60_5, stL1_53_60_6, stL1_53_60_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (G_53_60 ++ XZ_53_60) 305530 = qR1_53_60.getD 0 0 := by
  have hlen : csR_53_60.length = 4 := by decide +kernel
  have hfl : csR_53_60.flatten = G_53_60 ++ XZ_53_60 := by decide +kernel
  have hq : qR1_53_60.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_53_60 (fun k => qR1_53_60.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_53_60_0, stR1_53_60_1, stR1_53_60_2, stR1_53_60_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_53_60 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_53_60 ++ LWL_53_60) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_53_60 ++ XZ_53_60) 305530 := by
  rw [evL1_53_60, evR1_53_60]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
