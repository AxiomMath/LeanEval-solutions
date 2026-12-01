module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_38_45
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_38_45_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 0 []) (qL1_38_45.getD 1 0) = qL1_38_45.getD 0 0 := by decide +kernel

theorem stL1_38_45_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 1 []) (qL1_38_45.getD 2 0) = qL1_38_45.getD 1 0 := by decide +kernel

theorem stL1_38_45_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 2 []) (qL1_38_45.getD 3 0) = qL1_38_45.getD 2 0 := by decide +kernel

theorem stL1_38_45_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 3 []) (qL1_38_45.getD 4 0) = qL1_38_45.getD 3 0 := by decide +kernel

theorem stL1_38_45_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 4 []) (qL1_38_45.getD 5 0) = qL1_38_45.getD 4 0 := by decide +kernel

theorem stL1_38_45_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 5 []) (qL1_38_45.getD 6 0) = qL1_38_45.getD 5 0 := by decide +kernel

theorem stL1_38_45_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 6 []) (qL1_38_45.getD 7 0) = qL1_38_45.getD 6 0 := by decide +kernel

theorem stR1_38_45_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 0 []) (qR1_38_45.getD 1 0) = qR1_38_45.getD 0 0 := by decide +kernel

theorem stR1_38_45_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 1 []) (qR1_38_45.getD 2 0) = qR1_38_45.getD 1 0 := by decide +kernel

theorem stR1_38_45_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 2 []) (qR1_38_45.getD 3 0) = qR1_38_45.getD 2 0 := by decide +kernel

theorem stR1_38_45_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 3 []) (qR1_38_45.getD 4 0) = qR1_38_45.getD 3 0 := by decide +kernel

theorem evL1_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_38_45 ++ LWL_38_45) 305530 = qL1_38_45.getD 0 0 := by
  have hlen : csL_38_45.length = 7 := by decide +kernel
  have hfl : csL_38_45.flatten = XZ_38_45 ++ LWL_38_45 := by decide +kernel
  have hq : qL1_38_45.getD 7 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_38_45 (fun k => qL1_38_45.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_38_45_0, stL1_38_45_1, stL1_38_45_2, stL1_38_45_3, stL1_38_45_4, stL1_38_45_5, stL1_38_45_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (G_38_45 ++ XZ_38_45) 305530 = qR1_38_45.getD 0 0 := by
  have hlen : csR_38_45.length = 4 := by decide +kernel
  have hfl : csR_38_45.flatten = G_38_45 ++ XZ_38_45 := by decide +kernel
  have hq : qR1_38_45.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_38_45 (fun k => qR1_38_45.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_38_45_0, stR1_38_45_1, stR1_38_45_2, stR1_38_45_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_38_45 ++ LWL_38_45) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_38_45 ++ XZ_38_45) 305530 := by
  rw [evL1_38_45, evR1_38_45]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
