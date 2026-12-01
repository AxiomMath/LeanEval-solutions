module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_1_2
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 0 []) (qL1_1_2.getD 1 0) = qL1_1_2.getD 0 0 := by decide +kernel

theorem stL1_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 1 []) (qL1_1_2.getD 2 0) = qL1_1_2.getD 1 0 := by decide +kernel

theorem stL1_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 2 []) (qL1_1_2.getD 3 0) = qL1_1_2.getD 2 0 := by decide +kernel

theorem stL1_1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 3 []) (qL1_1_2.getD 4 0) = qL1_1_2.getD 3 0 := by decide +kernel

theorem stR1_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 0 []) (qR1_1_2.getD 1 0) = qR1_1_2.getD 0 0 := by decide +kernel

theorem stR1_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 1 []) (qR1_1_2.getD 2 0) = qR1_1_2.getD 1 0 := by decide +kernel

theorem stR1_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 2 []) (qR1_1_2.getD 3 0) = qR1_1_2.getD 2 0 := by decide +kernel

theorem evL1_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 305530 = qL1_1_2.getD 0 0 := by
  have hlen : csL_1_2.length = 4 := by decide +kernel
  have hfl : csL_1_2.flatten = XZ_1_2 ++ LWL_1_2 := by decide +kernel
  have hq : qL1_1_2.getD 4 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_1_2 (fun k => qL1_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_1_2_0, stL1_1_2_1, stL1_1_2_2, stL1_1_2_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 305530 = qR1_1_2.getD 0 0 := by
  have hlen : csR_1_2.length = 3 := by decide +kernel
  have hfl : csR_1_2.flatten = G_1_2 ++ XZ_1_2 := by decide +kernel
  have hq : qR1_1_2.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_1_2 (fun k => qR1_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_1_2_0, stR1_1_2_1, stR1_1_2_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 305530 := by
  rw [evL1_1_2, evR1_1_2]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
