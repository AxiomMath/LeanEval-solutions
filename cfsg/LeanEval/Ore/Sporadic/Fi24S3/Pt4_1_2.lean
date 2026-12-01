module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_1_2
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 0 []) (qL4_1_2.getD 1 0) = qL4_1_2.getD 0 0 := by decide +kernel

theorem stL4_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 1 []) (qL4_1_2.getD 2 0) = qL4_1_2.getD 1 0 := by decide +kernel

theorem stL4_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 2 []) (qL4_1_2.getD 3 0) = qL4_1_2.getD 2 0 := by decide +kernel

theorem stL4_1_2_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_1_2.getD 3 []) (qL4_1_2.getD 4 0) = qL4_1_2.getD 3 0 := by decide +kernel

theorem stR4_1_2_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 0 []) (qR4_1_2.getD 1 0) = qR4_1_2.getD 0 0 := by decide +kernel

theorem stR4_1_2_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 1 []) (qR4_1_2.getD 2 0) = qR4_1_2.getD 1 0 := by decide +kernel

theorem stR4_1_2_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_1_2.getD 2 []) (qR4_1_2.getD 3 0) = qR4_1_2.getD 2 0 := by decide +kernel

theorem evL4_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 266275 = qL4_1_2.getD 0 0 := by
  have hlen : csL_1_2.length = 4 := by decide +kernel
  have hfl : csL_1_2.flatten = XZ_1_2 ++ LWL_1_2 := by decide +kernel
  have hq : qL4_1_2.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_1_2 (fun k => qL4_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_1_2_0, stL4_1_2_1, stL4_1_2_2, stL4_1_2_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 266275 = qR4_1_2.getD 0 0 := by
  have hlen : csR_1_2.length = 3 := by decide +kernel
  have hfl : csR_1_2.flatten = G_1_2 ++ XZ_1_2 := by decide +kernel
  have hq : qR4_1_2.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_1_2 (fun k => qR4_1_2.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_1_2_0, stR4_1_2_1, stR4_1_2_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_1_2 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_1_2 ++ LWL_1_2) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_1_2 ++ XZ_1_2) 266275 := by
  rw [evL4_1_2, evR4_1_2]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
