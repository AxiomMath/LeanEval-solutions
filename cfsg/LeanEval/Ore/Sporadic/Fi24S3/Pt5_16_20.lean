module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_16_20
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 0 []) (qL5_16_20.getD 1 0) = qL5_16_20.getD 0 0 := by decide +kernel

theorem stL5_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 1 []) (qL5_16_20.getD 2 0) = qL5_16_20.getD 1 0 := by decide +kernel

theorem stL5_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 2 []) (qL5_16_20.getD 3 0) = qL5_16_20.getD 2 0 := by decide +kernel

theorem stL5_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 3 []) (qL5_16_20.getD 4 0) = qL5_16_20.getD 3 0 := by decide +kernel

theorem stL5_16_20_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 4 []) (qL5_16_20.getD 5 0) = qL5_16_20.getD 4 0 := by decide +kernel

theorem stL5_16_20_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 5 []) (qL5_16_20.getD 6 0) = qL5_16_20.getD 5 0 := by decide +kernel

theorem stL5_16_20_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 6 []) (qL5_16_20.getD 7 0) = qL5_16_20.getD 6 0 := by decide +kernel

theorem stL5_16_20_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 7 []) (qL5_16_20.getD 8 0) = qL5_16_20.getD 7 0 := by decide +kernel

theorem stL5_16_20_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 8 []) (qL5_16_20.getD 9 0) = qL5_16_20.getD 8 0 := by decide +kernel

theorem stR5_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 0 []) (qR5_16_20.getD 1 0) = qR5_16_20.getD 0 0 := by decide +kernel

theorem stR5_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 1 []) (qR5_16_20.getD 2 0) = qR5_16_20.getD 1 0 := by decide +kernel

theorem stR5_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 2 []) (qR5_16_20.getD 3 0) = qR5_16_20.getD 2 0 := by decide +kernel

theorem stR5_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 3 []) (qR5_16_20.getD 4 0) = qR5_16_20.getD 3 0 := by decide +kernel

theorem evL5_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 186844 = qL5_16_20.getD 0 0 := by
  have hlen : csL_16_20.length = 9 := by decide +kernel
  have hfl : csL_16_20.flatten = XZ_16_20 ++ LWL_16_20 := by decide +kernel
  have hq : qL5_16_20.getD 9 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_16_20 (fun k => qL5_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_16_20_0, stL5_16_20_1, stL5_16_20_2, stL5_16_20_3, stL5_16_20_4, stL5_16_20_5, stL5_16_20_6, stL5_16_20_7, stL5_16_20_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 186844 = qR5_16_20.getD 0 0 := by
  have hlen : csR_16_20.length = 4 := by decide +kernel
  have hfl : csR_16_20.flatten = G_16_20 ++ XZ_16_20 := by decide +kernel
  have hq : qR5_16_20.getD 4 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_16_20 (fun k => qR5_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_16_20_0, stR5_16_20_1, stR5_16_20_2, stR5_16_20_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 186844 := by
  rw [evL5_16_20, evR5_16_20]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
