module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_23_28
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_23_28_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 0 []) (qL1_23_28.getD 1 0) = qL1_23_28.getD 0 0 := by decide +kernel

theorem stL1_23_28_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 1 []) (qL1_23_28.getD 2 0) = qL1_23_28.getD 1 0 := by decide +kernel

theorem stL1_23_28_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 2 []) (qL1_23_28.getD 3 0) = qL1_23_28.getD 2 0 := by decide +kernel

theorem stL1_23_28_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 3 []) (qL1_23_28.getD 4 0) = qL1_23_28.getD 3 0 := by decide +kernel

theorem stL1_23_28_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 4 []) (qL1_23_28.getD 5 0) = qL1_23_28.getD 4 0 := by decide +kernel

theorem stR1_23_28_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 0 []) (qR1_23_28.getD 1 0) = qR1_23_28.getD 0 0 := by decide +kernel

theorem stR1_23_28_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 1 []) (qR1_23_28.getD 2 0) = qR1_23_28.getD 1 0 := by decide +kernel

theorem stR1_23_28_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 2 []) (qR1_23_28.getD 3 0) = qR1_23_28.getD 2 0 := by decide +kernel

theorem evL1_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_23_28 ++ LWL_23_28) 305530 = qL1_23_28.getD 0 0 := by
  have hlen : csL_23_28.length = 5 := by decide +kernel
  have hfl : csL_23_28.flatten = XZ_23_28 ++ LWL_23_28 := by decide +kernel
  have hq : qL1_23_28.getD 5 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_23_28 (fun k => qL1_23_28.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_23_28_0, stL1_23_28_1, stL1_23_28_2, stL1_23_28_3, stL1_23_28_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (G_23_28 ++ XZ_23_28) 305530 = qR1_23_28.getD 0 0 := by
  have hlen : csR_23_28.length = 3 := by decide +kernel
  have hfl : csR_23_28.flatten = G_23_28 ++ XZ_23_28 := by decide +kernel
  have hq : qR1_23_28.getD 3 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_23_28 (fun k => qR1_23_28.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_23_28_0, stR1_23_28_1, stR1_23_28_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_23_28 ++ LWL_23_28) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_23_28 ++ XZ_23_28) 305530 := by
  rw [evL1_23_28, evR1_23_28]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
