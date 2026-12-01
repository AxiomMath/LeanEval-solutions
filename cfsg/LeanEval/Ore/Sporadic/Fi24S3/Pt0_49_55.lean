module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_49_55
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 0 []) (qL0_49_55.getD 1 0) = qL0_49_55.getD 0 0 := by decide +kernel

theorem stL0_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 1 []) (qL0_49_55.getD 2 0) = qL0_49_55.getD 1 0 := by decide +kernel

theorem stL0_49_55_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 2 []) (qL0_49_55.getD 3 0) = qL0_49_55.getD 2 0 := by decide +kernel

theorem stL0_49_55_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 3 []) (qL0_49_55.getD 4 0) = qL0_49_55.getD 3 0 := by decide +kernel

theorem stL0_49_55_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 4 []) (qL0_49_55.getD 5 0) = qL0_49_55.getD 4 0 := by decide +kernel

theorem stR0_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 0 []) (qR0_49_55.getD 1 0) = qR0_49_55.getD 0 0 := by decide +kernel

theorem stR0_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 1 []) (qR0_49_55.getD 2 0) = qR0_49_55.getD 1 0 := by decide +kernel

theorem evL0_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 0 = qL0_49_55.getD 0 0 := by
  have hlen : csL_49_55.length = 5 := by decide +kernel
  have hfl : csL_49_55.flatten = XZ_49_55 ++ LWL_49_55 := by decide +kernel
  have hq : qL0_49_55.getD 5 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_49_55 (fun k => qL0_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_49_55_0, stL0_49_55_1, stL0_49_55_2, stL0_49_55_3, stL0_49_55_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 0 = qR0_49_55.getD 0 0 := by
  have hlen : csR_49_55.length = 2 := by decide +kernel
  have hfl : csR_49_55.flatten = G_49_55 ++ XZ_49_55 := by decide +kernel
  have hq : qR0_49_55.getD 2 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_49_55 (fun k => qR0_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_49_55_0, stR0_49_55_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 0 := by
  rw [evL0_49_55, evR0_49_55]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
