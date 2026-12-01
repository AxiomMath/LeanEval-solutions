module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_9_8
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_9_8_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 0 []) (qL4_9_8.getD 1 0) = qL4_9_8.getD 0 0 := by decide +kernel

theorem stL4_9_8_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 1 []) (qL4_9_8.getD 2 0) = qL4_9_8.getD 1 0 := by decide +kernel

theorem stL4_9_8_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 2 []) (qL4_9_8.getD 3 0) = qL4_9_8.getD 2 0 := by decide +kernel

theorem stL4_9_8_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 3 []) (qL4_9_8.getD 4 0) = qL4_9_8.getD 3 0 := by decide +kernel

theorem stL4_9_8_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 4 []) (qL4_9_8.getD 5 0) = qL4_9_8.getD 4 0 := by decide +kernel

theorem stL4_9_8_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 5 []) (qL4_9_8.getD 6 0) = qL4_9_8.getD 5 0 := by decide +kernel

theorem stL4_9_8_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_9_8.getD 6 []) (qL4_9_8.getD 7 0) = qL4_9_8.getD 6 0 := by decide +kernel

theorem stR4_9_8_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_8.getD 0 []) (qR4_9_8.getD 1 0) = qR4_9_8.getD 0 0 := by decide +kernel

theorem stR4_9_8_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_9_8.getD 1 []) (qR4_9_8.getD 2 0) = qR4_9_8.getD 1 0 := by decide +kernel

theorem evL4_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_8 ++ LWL_9_8) 266275 = qL4_9_8.getD 0 0 := by
  have hlen : csL_9_8.length = 7 := by decide +kernel
  have hfl : csL_9_8.flatten = XZ_9_8 ++ LWL_9_8 := by decide +kernel
  have hq : qL4_9_8.getD 7 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_9_8 (fun k => qL4_9_8.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_9_8_0, stL4_9_8_1, stL4_9_8_2, stL4_9_8_3, stL4_9_8_4, stL4_9_8_5, stL4_9_8_6])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (G_9_8 ++ XZ_9_8) 266275 = qR4_9_8.getD 0 0 := by
  have hlen : csR_9_8.length = 2 := by decide +kernel
  have hfl : csR_9_8.flatten = G_9_8 ++ XZ_9_8 := by decide +kernel
  have hq : qR4_9_8.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_9_8 (fun k => qR4_9_8.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_9_8_0, stR4_9_8_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_9_8 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_9_8 ++ LWL_9_8) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_9_8 ++ XZ_9_8) 266275 := by
  rw [evL4_9_8, evR4_9_8]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
