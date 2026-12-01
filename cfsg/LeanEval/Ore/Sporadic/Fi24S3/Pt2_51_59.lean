module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_51_59
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_51_59_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 0 []) (qL2_51_59.getD 1 0) = qL2_51_59.getD 0 0 := by decide +kernel

theorem stL2_51_59_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 1 []) (qL2_51_59.getD 2 0) = qL2_51_59.getD 1 0 := by decide +kernel

theorem stL2_51_59_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 2 []) (qL2_51_59.getD 3 0) = qL2_51_59.getD 2 0 := by decide +kernel

theorem stL2_51_59_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 3 []) (qL2_51_59.getD 4 0) = qL2_51_59.getD 3 0 := by decide +kernel

theorem stL2_51_59_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 4 []) (qL2_51_59.getD 5 0) = qL2_51_59.getD 4 0 := by decide +kernel

theorem stR2_51_59_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 0 []) (qR2_51_59.getD 1 0) = qR2_51_59.getD 0 0 := by decide +kernel

theorem stR2_51_59_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 1 []) (qR2_51_59.getD 2 0) = qR2_51_59.getD 1 0 := by decide +kernel

theorem stR2_51_59_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 2 []) (qR2_51_59.getD 3 0) = qR2_51_59.getD 2 0 := by decide +kernel

theorem stR2_51_59_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 3 []) (qR2_51_59.getD 4 0) = qR2_51_59.getD 3 0 := by decide +kernel

theorem evL2_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_59 ++ LWL_51_59) 5604 = qL2_51_59.getD 0 0 := by
  have hlen : csL_51_59.length = 5 := by decide +kernel
  have hfl : csL_51_59.flatten = XZ_51_59 ++ LWL_51_59 := by decide +kernel
  have hq : qL2_51_59.getD 5 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_51_59 (fun k => qL2_51_59.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_51_59_0, stL2_51_59_1, stL2_51_59_2, stL2_51_59_3, stL2_51_59_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (G_51_59 ++ XZ_51_59) 5604 = qR2_51_59.getD 0 0 := by
  have hlen : csR_51_59.length = 4 := by decide +kernel
  have hfl : csR_51_59.flatten = G_51_59 ++ XZ_51_59 := by decide +kernel
  have hq : qR2_51_59.getD 4 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_51_59 (fun k => qR2_51_59.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_51_59_0, stR2_51_59_1, stR2_51_59_2, stR2_51_59_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_59 ++ LWL_51_59) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_51_59 ++ XZ_51_59) 5604 := by
  rw [evL2_51_59, evR2_51_59]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
