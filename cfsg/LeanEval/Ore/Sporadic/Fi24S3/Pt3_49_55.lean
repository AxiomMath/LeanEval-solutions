module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_49_55
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 0 []) (qL3_49_55.getD 1 0) = qL3_49_55.getD 0 0 := by decide +kernel

theorem stL3_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 1 []) (qL3_49_55.getD 2 0) = qL3_49_55.getD 1 0 := by decide +kernel

theorem stL3_49_55_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 2 []) (qL3_49_55.getD 3 0) = qL3_49_55.getD 2 0 := by decide +kernel

theorem stL3_49_55_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 3 []) (qL3_49_55.getD 4 0) = qL3_49_55.getD 3 0 := by decide +kernel

theorem stL3_49_55_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 4 []) (qL3_49_55.getD 5 0) = qL3_49_55.getD 4 0 := by decide +kernel

theorem stR3_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 0 []) (qR3_49_55.getD 1 0) = qR3_49_55.getD 0 0 := by decide +kernel

theorem stR3_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 1 []) (qR3_49_55.getD 2 0) = qR3_49_55.getD 1 0 := by decide +kernel

theorem evL3_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 221549 = qL3_49_55.getD 0 0 := by
  have hlen : csL_49_55.length = 5 := by decide +kernel
  have hfl : csL_49_55.flatten = XZ_49_55 ++ LWL_49_55 := by decide +kernel
  have hq : qL3_49_55.getD 5 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_49_55 (fun k => qL3_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_49_55_0, stL3_49_55_1, stL3_49_55_2, stL3_49_55_3, stL3_49_55_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 221549 = qR3_49_55.getD 0 0 := by
  have hlen : csR_49_55.length = 2 := by decide +kernel
  have hfl : csR_49_55.flatten = G_49_55 ++ XZ_49_55 := by decide +kernel
  have hq : qR3_49_55.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_49_55 (fun k => qR3_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_49_55_0, stR3_49_55_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 221549 := by
  rw [evL3_49_55, evR3_49_55]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
