module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_63_72
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_63_72_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 0 []) (qL5_63_72.getD 1 0) = qL5_63_72.getD 0 0 := by decide +kernel

theorem stL5_63_72_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 1 []) (qL5_63_72.getD 2 0) = qL5_63_72.getD 1 0 := by decide +kernel

theorem stL5_63_72_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 2 []) (qL5_63_72.getD 3 0) = qL5_63_72.getD 2 0 := by decide +kernel

theorem stL5_63_72_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 3 []) (qL5_63_72.getD 4 0) = qL5_63_72.getD 3 0 := by decide +kernel

theorem stL5_63_72_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 4 []) (qL5_63_72.getD 5 0) = qL5_63_72.getD 4 0 := by decide +kernel

theorem stL5_63_72_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 5 []) (qL5_63_72.getD 6 0) = qL5_63_72.getD 5 0 := by decide +kernel

theorem stL5_63_72_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 6 []) (qL5_63_72.getD 7 0) = qL5_63_72.getD 6 0 := by decide +kernel

theorem stL5_63_72_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 7 []) (qL5_63_72.getD 8 0) = qL5_63_72.getD 7 0 := by decide +kernel

theorem stL5_63_72_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 8 []) (qL5_63_72.getD 9 0) = qL5_63_72.getD 8 0 := by decide +kernel

theorem stL5_63_72_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 9 []) (qL5_63_72.getD 10 0) = qL5_63_72.getD 9 0 := by decide +kernel

theorem stL5_63_72_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 10 []) (qL5_63_72.getD 11 0) = qL5_63_72.getD 10 0 := by decide +kernel

theorem stL5_63_72_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 11 []) (qL5_63_72.getD 12 0) = qL5_63_72.getD 11 0 := by decide +kernel

theorem stL5_63_72_12 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 12 []) (qL5_63_72.getD 13 0) = qL5_63_72.getD 12 0 := by decide +kernel

theorem stL5_63_72_13 : apF (letN CFSG.KD.Fi24Net.NW) (csL_63_72.getD 13 []) (qL5_63_72.getD 14 0) = qL5_63_72.getD 13 0 := by decide +kernel

theorem stR5_63_72_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_63_72.getD 0 []) (qR5_63_72.getD 1 0) = qR5_63_72.getD 0 0 := by decide +kernel

theorem stR5_63_72_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_63_72.getD 1 []) (qR5_63_72.getD 2 0) = qR5_63_72.getD 1 0 := by decide +kernel

theorem stR5_63_72_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_63_72.getD 2 []) (qR5_63_72.getD 3 0) = qR5_63_72.getD 2 0 := by decide +kernel

theorem stR5_63_72_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_63_72.getD 3 []) (qR5_63_72.getD 4 0) = qR5_63_72.getD 3 0 := by decide +kernel

theorem evL5_63_72 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_63_72 ++ LWL_63_72) 186844 = qL5_63_72.getD 0 0 := by
  have hlen : csL_63_72.length = 14 := by decide +kernel
  have hfl : csL_63_72.flatten = XZ_63_72 ++ LWL_63_72 := by decide +kernel
  have hq : qL5_63_72.getD 14 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_63_72 (fun k => qL5_63_72.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_63_72_0, stL5_63_72_1, stL5_63_72_2, stL5_63_72_3, stL5_63_72_4, stL5_63_72_5, stL5_63_72_6, stL5_63_72_7, stL5_63_72_8, stL5_63_72_9, stL5_63_72_10, stL5_63_72_11, stL5_63_72_12, stL5_63_72_13])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_63_72 : apF (letN CFSG.KD.Fi24Net.NW) (G_63_72 ++ XZ_63_72) 186844 = qR5_63_72.getD 0 0 := by
  have hlen : csR_63_72.length = 4 := by decide +kernel
  have hfl : csR_63_72.flatten = G_63_72 ++ XZ_63_72 := by decide +kernel
  have hq : qR5_63_72.getD 4 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_63_72 (fun k => qR5_63_72.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_63_72_0, stR5_63_72_1, stR5_63_72_2, stR5_63_72_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_63_72 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_63_72 ++ LWL_63_72) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_63_72 ++ XZ_63_72) 186844 := by
  rw [evL5_63_72, evR5_63_72]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
