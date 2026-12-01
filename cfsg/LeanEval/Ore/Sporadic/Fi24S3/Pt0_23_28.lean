module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_23_28
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_23_28_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 0 []) (qL0_23_28.getD 1 0) = qL0_23_28.getD 0 0 := by decide +kernel

theorem stL0_23_28_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 1 []) (qL0_23_28.getD 2 0) = qL0_23_28.getD 1 0 := by decide +kernel

theorem stL0_23_28_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 2 []) (qL0_23_28.getD 3 0) = qL0_23_28.getD 2 0 := by decide +kernel

theorem stL0_23_28_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 3 []) (qL0_23_28.getD 4 0) = qL0_23_28.getD 3 0 := by decide +kernel

theorem stL0_23_28_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_23_28.getD 4 []) (qL0_23_28.getD 5 0) = qL0_23_28.getD 4 0 := by decide +kernel

theorem stR0_23_28_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 0 []) (qR0_23_28.getD 1 0) = qR0_23_28.getD 0 0 := by decide +kernel

theorem stR0_23_28_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 1 []) (qR0_23_28.getD 2 0) = qR0_23_28.getD 1 0 := by decide +kernel

theorem stR0_23_28_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_23_28.getD 2 []) (qR0_23_28.getD 3 0) = qR0_23_28.getD 2 0 := by decide +kernel

theorem evL0_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_23_28 ++ LWL_23_28) 0 = qL0_23_28.getD 0 0 := by
  have hlen : csL_23_28.length = 5 := by decide +kernel
  have hfl : csL_23_28.flatten = XZ_23_28 ++ LWL_23_28 := by decide +kernel
  have hq : qL0_23_28.getD 5 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_23_28 (fun k => qL0_23_28.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_23_28_0, stL0_23_28_1, stL0_23_28_2, stL0_23_28_3, stL0_23_28_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (G_23_28 ++ XZ_23_28) 0 = qR0_23_28.getD 0 0 := by
  have hlen : csR_23_28.length = 3 := by decide +kernel
  have hfl : csR_23_28.flatten = G_23_28 ++ XZ_23_28 := by decide +kernel
  have hq : qR0_23_28.getD 3 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_23_28 (fun k => qR0_23_28.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_23_28_0, stR0_23_28_1, stR0_23_28_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_23_28 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_23_28 ++ LWL_23_28) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_23_28 ++ XZ_23_28) 0 := by
  rw [evL0_23_28, evR0_23_28]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
