module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_49_55
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 0 []) (qL1_49_55.getD 1 0) = qL1_49_55.getD 0 0 := by decide +kernel

theorem stL1_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 1 []) (qL1_49_55.getD 2 0) = qL1_49_55.getD 1 0 := by decide +kernel

theorem stL1_49_55_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 2 []) (qL1_49_55.getD 3 0) = qL1_49_55.getD 2 0 := by decide +kernel

theorem stL1_49_55_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 3 []) (qL1_49_55.getD 4 0) = qL1_49_55.getD 3 0 := by decide +kernel

theorem stL1_49_55_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_49_55.getD 4 []) (qL1_49_55.getD 5 0) = qL1_49_55.getD 4 0 := by decide +kernel

theorem stR1_49_55_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 0 []) (qR1_49_55.getD 1 0) = qR1_49_55.getD 0 0 := by decide +kernel

theorem stR1_49_55_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_49_55.getD 1 []) (qR1_49_55.getD 2 0) = qR1_49_55.getD 1 0 := by decide +kernel

theorem evL1_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 305530 = qL1_49_55.getD 0 0 := by
  have hlen : csL_49_55.length = 5 := by decide +kernel
  have hfl : csL_49_55.flatten = XZ_49_55 ++ LWL_49_55 := by decide +kernel
  have hq : qL1_49_55.getD 5 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_49_55 (fun k => qL1_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_49_55_0, stL1_49_55_1, stL1_49_55_2, stL1_49_55_3, stL1_49_55_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 305530 = qR1_49_55.getD 0 0 := by
  have hlen : csR_49_55.length = 2 := by decide +kernel
  have hfl : csR_49_55.flatten = G_49_55 ++ XZ_49_55 := by decide +kernel
  have hq : qR1_49_55.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_49_55 (fun k => qR1_49_55.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_49_55_0, stR1_49_55_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_49_55 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_49_55 ++ LWL_49_55) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_49_55 ++ XZ_49_55) 305530 := by
  rw [evL1_49_55, evR1_49_55]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
