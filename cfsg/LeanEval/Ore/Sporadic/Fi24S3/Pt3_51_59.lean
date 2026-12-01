module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_51_59
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_51_59_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 0 []) (qL3_51_59.getD 1 0) = qL3_51_59.getD 0 0 := by decide +kernel

theorem stL3_51_59_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 1 []) (qL3_51_59.getD 2 0) = qL3_51_59.getD 1 0 := by decide +kernel

theorem stL3_51_59_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 2 []) (qL3_51_59.getD 3 0) = qL3_51_59.getD 2 0 := by decide +kernel

theorem stL3_51_59_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 3 []) (qL3_51_59.getD 4 0) = qL3_51_59.getD 3 0 := by decide +kernel

theorem stL3_51_59_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_51_59.getD 4 []) (qL3_51_59.getD 5 0) = qL3_51_59.getD 4 0 := by decide +kernel

theorem stR3_51_59_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 0 []) (qR3_51_59.getD 1 0) = qR3_51_59.getD 0 0 := by decide +kernel

theorem stR3_51_59_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 1 []) (qR3_51_59.getD 2 0) = qR3_51_59.getD 1 0 := by decide +kernel

theorem stR3_51_59_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 2 []) (qR3_51_59.getD 3 0) = qR3_51_59.getD 2 0 := by decide +kernel

theorem stR3_51_59_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_51_59.getD 3 []) (qR3_51_59.getD 4 0) = qR3_51_59.getD 3 0 := by decide +kernel

theorem evL3_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_59 ++ LWL_51_59) 221549 = qL3_51_59.getD 0 0 := by
  have hlen : csL_51_59.length = 5 := by decide +kernel
  have hfl : csL_51_59.flatten = XZ_51_59 ++ LWL_51_59 := by decide +kernel
  have hq : qL3_51_59.getD 5 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_51_59 (fun k => qL3_51_59.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_51_59_0, stL3_51_59_1, stL3_51_59_2, stL3_51_59_3, stL3_51_59_4])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (G_51_59 ++ XZ_51_59) 221549 = qR3_51_59.getD 0 0 := by
  have hlen : csR_51_59.length = 4 := by decide +kernel
  have hfl : csR_51_59.flatten = G_51_59 ++ XZ_51_59 := by decide +kernel
  have hq : qR3_51_59.getD 4 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_51_59 (fun k => qR3_51_59.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_51_59_0, stR3_51_59_1, stR3_51_59_2, stR3_51_59_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_51_59 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_51_59 ++ LWL_51_59) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_51_59 ++ XZ_51_59) 221549 := by
  rw [evL3_51_59, evR3_51_59]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
