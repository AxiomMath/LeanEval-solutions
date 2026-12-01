module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_11_12
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_11_12_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_11_12.getD 0 []) (qL4_11_12.getD 1 0) = qL4_11_12.getD 0 0 := by decide +kernel

theorem stL4_11_12_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_11_12.getD 1 []) (qL4_11_12.getD 2 0) = qL4_11_12.getD 1 0 := by decide +kernel

theorem stL4_11_12_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_11_12.getD 2 []) (qL4_11_12.getD 3 0) = qL4_11_12.getD 2 0 := by decide +kernel

theorem stL4_11_12_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_11_12.getD 3 []) (qL4_11_12.getD 4 0) = qL4_11_12.getD 3 0 := by decide +kernel

theorem stR4_11_12_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_11_12.getD 0 []) (qR4_11_12.getD 1 0) = qR4_11_12.getD 0 0 := by decide +kernel

theorem stR4_11_12_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_11_12.getD 1 []) (qR4_11_12.getD 2 0) = qR4_11_12.getD 1 0 := by decide +kernel

theorem stR4_11_12_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_11_12.getD 2 []) (qR4_11_12.getD 3 0) = qR4_11_12.getD 2 0 := by decide +kernel

theorem evL4_11_12 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_11_12 ++ LWL_11_12) 266275 = qL4_11_12.getD 0 0 := by
  have hlen : csL_11_12.length = 4 := by decide +kernel
  have hfl : csL_11_12.flatten = XZ_11_12 ++ LWL_11_12 := by decide +kernel
  have hq : qL4_11_12.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_11_12 (fun k => qL4_11_12.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_11_12_0, stL4_11_12_1, stL4_11_12_2, stL4_11_12_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_11_12 : apF (letN CFSG.KD.Fi24Net.NW) (G_11_12 ++ XZ_11_12) 266275 = qR4_11_12.getD 0 0 := by
  have hlen : csR_11_12.length = 3 := by decide +kernel
  have hfl : csR_11_12.flatten = G_11_12 ++ XZ_11_12 := by decide +kernel
  have hq : qR4_11_12.getD 3 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_11_12 (fun k => qR4_11_12.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_11_12_0, stR4_11_12_1, stR4_11_12_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_11_12 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_11_12 ++ LWL_11_12) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_11_12 ++ XZ_11_12) 266275 := by
  rw [evL4_11_12, evR4_11_12]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
