module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_49_55
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL5_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 0 []) (qL5_49_55.getD 1 0) = qL5_49_55.getD 0 0 := by decide +kernel

theorem stL5_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 1 []) (qL5_49_55.getD 2 0) = qL5_49_55.getD 1 0 := by decide +kernel

theorem stL5_49_55_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 2 []) (qL5_49_55.getD 3 0) = qL5_49_55.getD 2 0 := by decide +kernel

theorem stL5_49_55_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 3 []) (qL5_49_55.getD 4 0) = qL5_49_55.getD 3 0 := by decide +kernel

theorem stL5_49_55_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 4 []) (qL5_49_55.getD 5 0) = qL5_49_55.getD 4 0 := by decide +kernel

theorem stR5_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 0 []) (qR5_49_55.getD 1 0) = qR5_49_55.getD 0 0 := by decide +kernel

theorem stR5_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 1 []) (qR5_49_55.getD 2 0) = qR5_49_55.getD 1 0 := by decide +kernel

theorem evL5_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 186844 = qL5_49_55.getD 0 0 := by
  have hlen : csL_49_55.length = 5 := by decide +kernel
  have hfl : csL_49_55.flatten = XZ_49_55 ++ LWL_49_55 := by decide +kernel
  have hq : qL5_49_55.getD 5 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_49_55 (fun k => qL5_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL5_49_55_0, stL5_49_55_1, stL5_49_55_2, stL5_49_55_3, stL5_49_55_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR5_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 186844 = qR5_49_55.getD 0 0 := by
  have hlen : csR_49_55.length = 2 := by decide +kernel
  have hfl : csR_49_55.flatten = G_49_55 ++ XZ_49_55 := by decide +kernel
  have hq : qR5_49_55.getD 2 0 = 186844 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_49_55 (fun k => qR5_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR5_49_55_0, stR5_49_55_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top5_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 186844 = apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 186844 := by
  rw [evL5_49_55, evR5_49_55]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
