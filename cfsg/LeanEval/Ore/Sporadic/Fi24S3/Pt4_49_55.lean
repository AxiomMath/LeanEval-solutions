module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_49_55
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL4_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 0 []) (qL4_49_55.getD 1 0) = qL4_49_55.getD 0 0 := by decide +kernel

theorem stL4_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 1 []) (qL4_49_55.getD 2 0) = qL4_49_55.getD 1 0 := by decide +kernel

theorem stL4_49_55_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 2 []) (qL4_49_55.getD 3 0) = qL4_49_55.getD 2 0 := by decide +kernel

theorem stL4_49_55_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 3 []) (qL4_49_55.getD 4 0) = qL4_49_55.getD 3 0 := by decide +kernel

theorem stL4_49_55_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 4 []) (qL4_49_55.getD 5 0) = qL4_49_55.getD 4 0 := by decide +kernel

theorem stR4_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 0 []) (qR4_49_55.getD 1 0) = qR4_49_55.getD 0 0 := by decide +kernel

theorem stR4_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 1 []) (qR4_49_55.getD 2 0) = qR4_49_55.getD 1 0 := by decide +kernel

theorem evL4_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 266275 = qL4_49_55.getD 0 0 := by
  have hlen : csL_49_55.length = 5 := by decide +kernel
  have hfl : csL_49_55.flatten = XZ_49_55 ++ LWL_49_55 := by decide +kernel
  have hq : qL4_49_55.getD 5 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_49_55 (fun k => qL4_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL4_49_55_0, stL4_49_55_1, stL4_49_55_2, stL4_49_55_3, stL4_49_55_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR4_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 266275 = qR4_49_55.getD 0 0 := by
  have hlen : csR_49_55.length = 2 := by decide +kernel
  have hfl : csR_49_55.flatten = G_49_55 ++ XZ_49_55 := by decide +kernel
  have hq : qR4_49_55.getD 2 0 = 266275 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_49_55 (fun k => qR4_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR4_49_55_0, stR4_49_55_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top4_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 266275 = apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 266275 := by
  rw [evL4_49_55, evR4_49_55]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
