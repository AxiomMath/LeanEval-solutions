module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_16_20
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 0 []) (qL4_16_20.getD 1 0) = qL4_16_20.getD 0 0 := by decide +kernel

theorem stL4_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 1 []) (qL4_16_20.getD 2 0) = qL4_16_20.getD 1 0 := by decide +kernel

theorem stL4_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 2 []) (qL4_16_20.getD 3 0) = qL4_16_20.getD 2 0 := by decide +kernel

theorem stL4_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 3 []) (qL4_16_20.getD 4 0) = qL4_16_20.getD 3 0 := by decide +kernel

theorem stL4_16_20_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 4 []) (qL4_16_20.getD 5 0) = qL4_16_20.getD 4 0 := by decide +kernel

theorem stL4_16_20_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 5 []) (qL4_16_20.getD 6 0) = qL4_16_20.getD 5 0 := by decide +kernel

theorem stL4_16_20_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 6 []) (qL4_16_20.getD 7 0) = qL4_16_20.getD 6 0 := by decide +kernel

theorem stL4_16_20_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 7 []) (qL4_16_20.getD 8 0) = qL4_16_20.getD 7 0 := by decide +kernel

theorem stL4_16_20_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 8 []) (qL4_16_20.getD 9 0) = qL4_16_20.getD 8 0 := by decide +kernel

theorem stR4_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 0 []) (qR4_16_20.getD 1 0) = qR4_16_20.getD 0 0 := by decide +kernel

theorem stR4_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 1 []) (qR4_16_20.getD 2 0) = qR4_16_20.getD 1 0 := by decide +kernel

theorem stR4_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 2 []) (qR4_16_20.getD 3 0) = qR4_16_20.getD 2 0 := by decide +kernel

theorem stR4_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 3 []) (qR4_16_20.getD 4 0) = qR4_16_20.getD 3 0 := by decide +kernel

theorem evL4_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 266275 = qL4_16_20.getD 0 0 := by
  have hlen : csL_16_20.length = 9 := by decide +kernel
  have hfl : csL_16_20.flatten = XZ_16_20 ++ LWL_16_20 := by decide +kernel
  have hq : qL4_16_20.getD 9 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_16_20 (fun k => qL4_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_16_20_0, stL4_16_20_1, stL4_16_20_2, stL4_16_20_3, stL4_16_20_4, stL4_16_20_5, stL4_16_20_6, stL4_16_20_7, stL4_16_20_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 266275 = qR4_16_20.getD 0 0 := by
  have hlen : csR_16_20.length = 4 := by decide +kernel
  have hfl : csR_16_20.flatten = G_16_20 ++ XZ_16_20 := by decide +kernel
  have hq : qR4_16_20.getD 4 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_16_20 (fun k => qR4_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_16_20_0, stR4_16_20_1, stR4_16_20_2, stR4_16_20_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 266275 := by
  rw [evL4_16_20, evR4_16_20]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
