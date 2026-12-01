module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_6_7
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_6_7_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 0 []) (qL1_6_7.getD 1 0) = qL1_6_7.getD 0 0 := by decide +kernel

theorem stL1_6_7_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 1 []) (qL1_6_7.getD 2 0) = qL1_6_7.getD 1 0 := by decide +kernel

theorem stL1_6_7_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 2 []) (qL1_6_7.getD 3 0) = qL1_6_7.getD 2 0 := by decide +kernel

theorem stL1_6_7_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_6_7.getD 3 []) (qL1_6_7.getD 4 0) = qL1_6_7.getD 3 0 := by decide +kernel

theorem stR1_6_7_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 0 []) (qR1_6_7.getD 1 0) = qR1_6_7.getD 0 0 := by decide +kernel

theorem stR1_6_7_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 1 []) (qR1_6_7.getD 2 0) = qR1_6_7.getD 1 0 := by decide +kernel

theorem stR1_6_7_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 2 []) (qR1_6_7.getD 3 0) = qR1_6_7.getD 2 0 := by decide +kernel

theorem stR1_6_7_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_6_7.getD 3 []) (qR1_6_7.getD 4 0) = qR1_6_7.getD 3 0 := by decide +kernel

theorem evL1_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_6_7 ++ LWL_6_7) 305530 = qL1_6_7.getD 0 0 := by
  have hlen : csL_6_7.length = 4 := by decide +kernel
  have hfl : csL_6_7.flatten = XZ_6_7 ++ LWL_6_7 := by decide +kernel
  have hq : qL1_6_7.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_6_7 (fun k => qL1_6_7.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_6_7_0, stL1_6_7_1, stL1_6_7_2, stL1_6_7_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (G_6_7 ++ XZ_6_7) 305530 = qR1_6_7.getD 0 0 := by
  have hlen : csR_6_7.length = 4 := by decide +kernel
  have hfl : csR_6_7.flatten = G_6_7 ++ XZ_6_7 := by decide +kernel
  have hq : qR1_6_7.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_6_7 (fun k => qR1_6_7.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_6_7_0, stR1_6_7_1, stR1_6_7_2, stR1_6_7_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_6_7 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_6_7 ++ LWL_6_7) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_6_7 ++ XZ_6_7) 305530 := by
  rw [evL1_6_7, evR1_6_7]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
