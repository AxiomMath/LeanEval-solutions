module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_37_43
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_37_43_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 0 []) (qL5_37_43.getD 1 0) = qL5_37_43.getD 0 0 := by decide +kernel

theorem stL5_37_43_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 1 []) (qL5_37_43.getD 2 0) = qL5_37_43.getD 1 0 := by decide +kernel

theorem stL5_37_43_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 2 []) (qL5_37_43.getD 3 0) = qL5_37_43.getD 2 0 := by decide +kernel

theorem stL5_37_43_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 3 []) (qL5_37_43.getD 4 0) = qL5_37_43.getD 3 0 := by decide +kernel

theorem stL5_37_43_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 4 []) (qL5_37_43.getD 5 0) = qL5_37_43.getD 4 0 := by decide +kernel

theorem stL5_37_43_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 5 []) (qL5_37_43.getD 6 0) = qL5_37_43.getD 5 0 := by decide +kernel

theorem stL5_37_43_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 6 []) (qL5_37_43.getD 7 0) = qL5_37_43.getD 6 0 := by decide +kernel

theorem stL5_37_43_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 7 []) (qL5_37_43.getD 8 0) = qL5_37_43.getD 7 0 := by decide +kernel

theorem stL5_37_43_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 8 []) (qL5_37_43.getD 9 0) = qL5_37_43.getD 8 0 := by decide +kernel

theorem stL5_37_43_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 9 []) (qL5_37_43.getD 10 0) = qL5_37_43.getD 9 0 := by decide +kernel

theorem stL5_37_43_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 10 []) (qL5_37_43.getD 11 0) = qL5_37_43.getD 10 0 := by decide +kernel

theorem stL5_37_43_11 : apF (letN CFSG.KD.Fi24Net.NW) (csL_37_43.getD 11 []) (qL5_37_43.getD 12 0) = qL5_37_43.getD 11 0 := by decide +kernel

theorem stR5_37_43_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 0 []) (qR5_37_43.getD 1 0) = qR5_37_43.getD 0 0 := by decide +kernel

theorem stR5_37_43_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 1 []) (qR5_37_43.getD 2 0) = qR5_37_43.getD 1 0 := by decide +kernel

theorem stR5_37_43_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_37_43.getD 2 []) (qR5_37_43.getD 3 0) = qR5_37_43.getD 2 0 := by decide +kernel

theorem evL5_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_37_43 ++ LWL_37_43) 186844 = qL5_37_43.getD 0 0 := by
  have hlen : csL_37_43.length = 12 := by decide +kernel
  have hfl : csL_37_43.flatten = XZ_37_43 ++ LWL_37_43 := by decide +kernel
  have hq : qL5_37_43.getD 12 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_37_43 (fun k => qL5_37_43.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_37_43_0, stL5_37_43_1, stL5_37_43_2, stL5_37_43_3, stL5_37_43_4, stL5_37_43_5, stL5_37_43_6, stL5_37_43_7, stL5_37_43_8, stL5_37_43_9, stL5_37_43_10, stL5_37_43_11])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (G_37_43 ++ XZ_37_43) 186844 = qR5_37_43.getD 0 0 := by
  have hlen : csR_37_43.length = 3 := by decide +kernel
  have hfl : csR_37_43.flatten = G_37_43 ++ XZ_37_43 := by decide +kernel
  have hq : qR5_37_43.getD 3 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_37_43 (fun k => qR5_37_43.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_37_43_0, stR5_37_43_1, stR5_37_43_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_37_43 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_37_43 ++ LWL_37_43) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_37_43 ++ XZ_37_43) 186844 := by
  rw [evL5_37_43, evR5_37_43]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
