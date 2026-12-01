module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_17_23
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 0 []) (qL1_17_23.getD 1 0) = qL1_17_23.getD 0 0 := by decide +kernel

theorem stL1_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 1 []) (qL1_17_23.getD 2 0) = qL1_17_23.getD 1 0 := by decide +kernel

theorem stL1_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 2 []) (qL1_17_23.getD 3 0) = qL1_17_23.getD 2 0 := by decide +kernel

theorem stL1_17_23_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 3 []) (qL1_17_23.getD 4 0) = qL1_17_23.getD 3 0 := by decide +kernel

theorem stL1_17_23_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 4 []) (qL1_17_23.getD 5 0) = qL1_17_23.getD 4 0 := by decide +kernel

theorem stL1_17_23_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 5 []) (qL1_17_23.getD 6 0) = qL1_17_23.getD 5 0 := by decide +kernel

theorem stR1_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 0 []) (qR1_17_23.getD 1 0) = qR1_17_23.getD 0 0 := by decide +kernel

theorem stR1_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 1 []) (qR1_17_23.getD 2 0) = qR1_17_23.getD 1 0 := by decide +kernel

theorem stR1_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 2 []) (qR1_17_23.getD 3 0) = qR1_17_23.getD 2 0 := by decide +kernel

theorem evL1_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 305530 = qL1_17_23.getD 0 0 := by
  have hlen : csL_17_23.length = 6 := by decide +kernel
  have hfl : csL_17_23.flatten = XZ_17_23 ++ LWL_17_23 := by decide +kernel
  have hq : qL1_17_23.getD 6 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_17_23 (fun k => qL1_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_17_23_0, stL1_17_23_1, stL1_17_23_2, stL1_17_23_3, stL1_17_23_4, stL1_17_23_5])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 305530 = qR1_17_23.getD 0 0 := by
  have hlen : csR_17_23.length = 3 := by decide +kernel
  have hfl : csR_17_23.flatten = G_17_23 ++ XZ_17_23 := by decide +kernel
  have hq : qR1_17_23.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_17_23 (fun k => qR1_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_17_23_0, stR1_17_23_1, stR1_17_23_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 305530 := by
  rw [evL1_17_23, evR1_17_23]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
