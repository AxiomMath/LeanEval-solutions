module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_17_23
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 0 []) (qL2_17_23.getD 1 0) = qL2_17_23.getD 0 0 := by decide +kernel

theorem stL2_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 1 []) (qL2_17_23.getD 2 0) = qL2_17_23.getD 1 0 := by decide +kernel

theorem stL2_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 2 []) (qL2_17_23.getD 3 0) = qL2_17_23.getD 2 0 := by decide +kernel

theorem stL2_17_23_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 3 []) (qL2_17_23.getD 4 0) = qL2_17_23.getD 3 0 := by decide +kernel

theorem stL2_17_23_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 4 []) (qL2_17_23.getD 5 0) = qL2_17_23.getD 4 0 := by decide +kernel

theorem stL2_17_23_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_17_23.getD 5 []) (qL2_17_23.getD 6 0) = qL2_17_23.getD 5 0 := by decide +kernel

theorem stR2_17_23_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 0 []) (qR2_17_23.getD 1 0) = qR2_17_23.getD 0 0 := by decide +kernel

theorem stR2_17_23_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 1 []) (qR2_17_23.getD 2 0) = qR2_17_23.getD 1 0 := by decide +kernel

theorem stR2_17_23_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_17_23.getD 2 []) (qR2_17_23.getD 3 0) = qR2_17_23.getD 2 0 := by decide +kernel

theorem evL2_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 5604 = qL2_17_23.getD 0 0 := by
  have hlen : csL_17_23.length = 6 := by decide +kernel
  have hfl : csL_17_23.flatten = XZ_17_23 ++ LWL_17_23 := by decide +kernel
  have hq : qL2_17_23.getD 6 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_17_23 (fun k => qL2_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_17_23_0, stL2_17_23_1, stL2_17_23_2, stL2_17_23_3, stL2_17_23_4, stL2_17_23_5])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 5604 = qR2_17_23.getD 0 0 := by
  have hlen : csR_17_23.length = 3 := by decide +kernel
  have hfl : csR_17_23.flatten = G_17_23 ++ XZ_17_23 := by decide +kernel
  have hq : qR2_17_23.getD 3 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_17_23 (fun k => qR2_17_23.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_17_23_0, stR2_17_23_1, stR2_17_23_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_17_23 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_17_23 ++ LWL_17_23) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_17_23 ++ XZ_17_23) 5604 := by
  rw [evL2_17_23, evR2_17_23]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
