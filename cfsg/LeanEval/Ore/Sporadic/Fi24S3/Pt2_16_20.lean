module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_16_20
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL2_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 0 []) (qL2_16_20.getD 1 0) = qL2_16_20.getD 0 0 := by decide +kernel

theorem stL2_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 1 []) (qL2_16_20.getD 2 0) = qL2_16_20.getD 1 0 := by decide +kernel

theorem stL2_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 2 []) (qL2_16_20.getD 3 0) = qL2_16_20.getD 2 0 := by decide +kernel

theorem stL2_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 3 []) (qL2_16_20.getD 4 0) = qL2_16_20.getD 3 0 := by decide +kernel

theorem stL2_16_20_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 4 []) (qL2_16_20.getD 5 0) = qL2_16_20.getD 4 0 := by decide +kernel

theorem stL2_16_20_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 5 []) (qL2_16_20.getD 6 0) = qL2_16_20.getD 5 0 := by decide +kernel

theorem stL2_16_20_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 6 []) (qL2_16_20.getD 7 0) = qL2_16_20.getD 6 0 := by decide +kernel

theorem stL2_16_20_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 7 []) (qL2_16_20.getD 8 0) = qL2_16_20.getD 7 0 := by decide +kernel

theorem stL2_16_20_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 8 []) (qL2_16_20.getD 9 0) = qL2_16_20.getD 8 0 := by decide +kernel

theorem stR2_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 0 []) (qR2_16_20.getD 1 0) = qR2_16_20.getD 0 0 := by decide +kernel

theorem stR2_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 1 []) (qR2_16_20.getD 2 0) = qR2_16_20.getD 1 0 := by decide +kernel

theorem stR2_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 2 []) (qR2_16_20.getD 3 0) = qR2_16_20.getD 2 0 := by decide +kernel

theorem stR2_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 3 []) (qR2_16_20.getD 4 0) = qR2_16_20.getD 3 0 := by decide +kernel

theorem evL2_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 5604 = qL2_16_20.getD 0 0 := by
  have hlen : csL_16_20.length = 9 := by decide +kernel
  have hfl : csL_16_20.flatten = XZ_16_20 ++ LWL_16_20 := by decide +kernel
  have hq : qL2_16_20.getD 9 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_16_20 (fun k => qL2_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL2_16_20_0, stL2_16_20_1, stL2_16_20_2, stL2_16_20_3, stL2_16_20_4, stL2_16_20_5, stL2_16_20_6, stL2_16_20_7, stL2_16_20_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR2_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 5604 = qR2_16_20.getD 0 0 := by
  have hlen : csR_16_20.length = 4 := by decide +kernel
  have hfl : csR_16_20.flatten = G_16_20 ++ XZ_16_20 := by decide +kernel
  have hq : qR2_16_20.getD 4 0 = 5604 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_16_20 (fun k => qR2_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR2_16_20_0, stR2_16_20_1, stR2_16_20_2, stR2_16_20_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top2_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 5604 = apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 5604 := by
  rw [evL2_16_20, evR2_16_20]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
