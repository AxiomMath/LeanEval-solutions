module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_5_6
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_5_6_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 0 []) (qL1_5_6.getD 1 0) = qL1_5_6.getD 0 0 := by decide +kernel

theorem stL1_5_6_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 1 []) (qL1_5_6.getD 2 0) = qL1_5_6.getD 1 0 := by decide +kernel

theorem stL1_5_6_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 2 []) (qL1_5_6.getD 3 0) = qL1_5_6.getD 2 0 := by decide +kernel

theorem stL1_5_6_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 3 []) (qL1_5_6.getD 4 0) = qL1_5_6.getD 3 0 := by decide +kernel

theorem stL1_5_6_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 4 []) (qL1_5_6.getD 5 0) = qL1_5_6.getD 4 0 := by decide +kernel

theorem stL1_5_6_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 5 []) (qL1_5_6.getD 6 0) = qL1_5_6.getD 5 0 := by decide +kernel

theorem stL1_5_6_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 6 []) (qL1_5_6.getD 7 0) = qL1_5_6.getD 6 0 := by decide +kernel

theorem stL1_5_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_5_6.getD 7 []) (qL1_5_6.getD 8 0) = qL1_5_6.getD 7 0 := by decide +kernel

theorem stR1_5_6_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_5_6.getD 0 []) (qR1_5_6.getD 1 0) = qR1_5_6.getD 0 0 := by decide +kernel

theorem stR1_5_6_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_5_6.getD 1 []) (qR1_5_6.getD 2 0) = qR1_5_6.getD 1 0 := by decide +kernel

theorem evL1_5_6 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_5_6 ++ LWL_5_6) 305530 = qL1_5_6.getD 0 0 := by
  have hlen : csL_5_6.length = 8 := by decide +kernel
  have hfl : csL_5_6.flatten = XZ_5_6 ++ LWL_5_6 := by decide +kernel
  have hq : qL1_5_6.getD 8 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_5_6 (fun k => qL1_5_6.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_5_6_0, stL1_5_6_1, stL1_5_6_2, stL1_5_6_3, stL1_5_6_4, stL1_5_6_5, stL1_5_6_6, stL1_5_6_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_5_6 : apF (letN CFSG.KD.Fi24Net.NW) (G_5_6 ++ XZ_5_6) 305530 = qR1_5_6.getD 0 0 := by
  have hlen : csR_5_6.length = 2 := by decide +kernel
  have hfl : csR_5_6.flatten = G_5_6 ++ XZ_5_6 := by decide +kernel
  have hq : qR1_5_6.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_5_6 (fun k => qR1_5_6.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_5_6_0, stR1_5_6_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_5_6 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_5_6 ++ LWL_5_6) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_5_6 ++ XZ_5_6) 305530 := by
  rw [evL1_5_6, evR1_5_6]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
