module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_9_8
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_9_8_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 0 []) (qL1_9_8.getD 1 0) = qL1_9_8.getD 0 0 := by decide +kernel

theorem stL1_9_8_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 1 []) (qL1_9_8.getD 2 0) = qL1_9_8.getD 1 0 := by decide +kernel

theorem stL1_9_8_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 2 []) (qL1_9_8.getD 3 0) = qL1_9_8.getD 2 0 := by decide +kernel

theorem stL1_9_8_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 3 []) (qL1_9_8.getD 4 0) = qL1_9_8.getD 3 0 := by decide +kernel

theorem stL1_9_8_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 4 []) (qL1_9_8.getD 5 0) = qL1_9_8.getD 4 0 := by decide +kernel

theorem stL1_9_8_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 5 []) (qL1_9_8.getD 6 0) = qL1_9_8.getD 5 0 := by decide +kernel

theorem stL1_9_8_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 6 []) (qL1_9_8.getD 7 0) = qL1_9_8.getD 6 0 := by decide +kernel

theorem stR1_9_8_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_8.getD 0 []) (qR1_9_8.getD 1 0) = qR1_9_8.getD 0 0 := by decide +kernel

theorem stR1_9_8_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_8.getD 1 []) (qR1_9_8.getD 2 0) = qR1_9_8.getD 1 0 := by decide +kernel

theorem evL1_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_8 ++ LWL_9_8) 305530 = qL1_9_8.getD 0 0 := by
  have hlen : csL_9_8.length = 7 := by decide +kernel
  have hfl : csL_9_8.flatten = XZ_9_8 ++ LWL_9_8 := by decide +kernel
  have hq : qL1_9_8.getD 7 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_9_8 (fun k => qL1_9_8.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_9_8_0, stL1_9_8_1, stL1_9_8_2, stL1_9_8_3, stL1_9_8_4, stL1_9_8_5, stL1_9_8_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (G_9_8 ++ XZ_9_8) 305530 = qR1_9_8.getD 0 0 := by
  have hlen : csR_9_8.length = 2 := by decide +kernel
  have hfl : csR_9_8.flatten = G_9_8 ++ XZ_9_8 := by decide +kernel
  have hq : qR1_9_8.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_9_8 (fun k => qR1_9_8.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_9_8_0, stR1_9_8_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_8 ++ LWL_9_8) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_9_8 ++ XZ_9_8) 305530 := by
  rw [evL1_9_8, evR1_9_8]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
