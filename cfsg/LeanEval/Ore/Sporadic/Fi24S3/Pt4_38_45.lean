module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_38_45
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_38_45_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 0 []) (qL4_38_45.getD 1 0) = qL4_38_45.getD 0 0 := by decide +kernel

theorem stL4_38_45_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 1 []) (qL4_38_45.getD 2 0) = qL4_38_45.getD 1 0 := by decide +kernel

theorem stL4_38_45_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 2 []) (qL4_38_45.getD 3 0) = qL4_38_45.getD 2 0 := by decide +kernel

theorem stL4_38_45_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 3 []) (qL4_38_45.getD 4 0) = qL4_38_45.getD 3 0 := by decide +kernel

theorem stL4_38_45_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 4 []) (qL4_38_45.getD 5 0) = qL4_38_45.getD 4 0 := by decide +kernel

theorem stL4_38_45_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 5 []) (qL4_38_45.getD 6 0) = qL4_38_45.getD 5 0 := by decide +kernel

theorem stL4_38_45_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_38_45.getD 6 []) (qL4_38_45.getD 7 0) = qL4_38_45.getD 6 0 := by decide +kernel

theorem stR4_38_45_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 0 []) (qR4_38_45.getD 1 0) = qR4_38_45.getD 0 0 := by decide +kernel

theorem stR4_38_45_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 1 []) (qR4_38_45.getD 2 0) = qR4_38_45.getD 1 0 := by decide +kernel

theorem stR4_38_45_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 2 []) (qR4_38_45.getD 3 0) = qR4_38_45.getD 2 0 := by decide +kernel

theorem stR4_38_45_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_38_45.getD 3 []) (qR4_38_45.getD 4 0) = qR4_38_45.getD 3 0 := by decide +kernel

theorem evL4_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_38_45 ++ LWL_38_45) 266275 = qL4_38_45.getD 0 0 := by
  have hlen : csL_38_45.length = 7 := by decide +kernel
  have hfl : csL_38_45.flatten = XZ_38_45 ++ LWL_38_45 := by decide +kernel
  have hq : qL4_38_45.getD 7 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_38_45 (fun k => qL4_38_45.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_38_45_0, stL4_38_45_1, stL4_38_45_2, stL4_38_45_3, stL4_38_45_4, stL4_38_45_5, stL4_38_45_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (G_38_45 ++ XZ_38_45) 266275 = qR4_38_45.getD 0 0 := by
  have hlen : csR_38_45.length = 4 := by decide +kernel
  have hfl : csR_38_45.flatten = G_38_45 ++ XZ_38_45 := by decide +kernel
  have hq : qR4_38_45.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_38_45 (fun k => qR4_38_45.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_38_45_0, stR4_38_45_1, stR4_38_45_2, stR4_38_45_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_38_45 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_38_45 ++ LWL_38_45) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_38_45 ++ XZ_38_45) 266275 := by
  rw [evL4_38_45, evR4_38_45]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
