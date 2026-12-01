module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_57_64
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_57_64_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 0 []) (qL0_57_64.getD 1 0) = qL0_57_64.getD 0 0 := by decide +kernel

theorem stL0_57_64_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 1 []) (qL0_57_64.getD 2 0) = qL0_57_64.getD 1 0 := by decide +kernel

theorem stL0_57_64_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 2 []) (qL0_57_64.getD 3 0) = qL0_57_64.getD 2 0 := by decide +kernel

theorem stL0_57_64_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 3 []) (qL0_57_64.getD 4 0) = qL0_57_64.getD 3 0 := by decide +kernel

theorem stL0_57_64_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 4 []) (qL0_57_64.getD 5 0) = qL0_57_64.getD 4 0 := by decide +kernel

theorem stL0_57_64_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 5 []) (qL0_57_64.getD 6 0) = qL0_57_64.getD 5 0 := by decide +kernel

theorem stL0_57_64_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 6 []) (qL0_57_64.getD 7 0) = qL0_57_64.getD 6 0 := by decide +kernel

theorem stL0_57_64_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 7 []) (qL0_57_64.getD 8 0) = qL0_57_64.getD 7 0 := by decide +kernel

theorem stL0_57_64_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 8 []) (qL0_57_64.getD 9 0) = qL0_57_64.getD 8 0 := by decide +kernel

theorem stL0_57_64_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 9 []) (qL0_57_64.getD 10 0) = qL0_57_64.getD 9 0 := by decide +kernel

theorem stL0_57_64_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_57_64.getD 10 []) (qL0_57_64.getD 11 0) = qL0_57_64.getD 10 0 := by decide +kernel

theorem stR0_57_64_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 0 []) (qR0_57_64.getD 1 0) = qR0_57_64.getD 0 0 := by decide +kernel

theorem stR0_57_64_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 1 []) (qR0_57_64.getD 2 0) = qR0_57_64.getD 1 0 := by decide +kernel

theorem stR0_57_64_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_57_64.getD 2 []) (qR0_57_64.getD 3 0) = qR0_57_64.getD 2 0 := by decide +kernel

theorem evL0_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_57_64 ++ LWL_57_64) 0 = qL0_57_64.getD 0 0 := by
  have hlen : csL_57_64.length = 11 := by decide +kernel
  have hfl : csL_57_64.flatten = XZ_57_64 ++ LWL_57_64 := by decide +kernel
  have hq : qL0_57_64.getD 11 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_57_64 (fun k => qL0_57_64.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_57_64_0, stL0_57_64_1, stL0_57_64_2, stL0_57_64_3, stL0_57_64_4, stL0_57_64_5, stL0_57_64_6, stL0_57_64_7, stL0_57_64_8, stL0_57_64_9, stL0_57_64_10])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (G_57_64 ++ XZ_57_64) 0 = qR0_57_64.getD 0 0 := by
  have hlen : csR_57_64.length = 3 := by decide +kernel
  have hfl : csR_57_64.flatten = G_57_64 ++ XZ_57_64 := by decide +kernel
  have hq : qR0_57_64.getD 3 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_57_64 (fun k => qR0_57_64.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_57_64_0, stR0_57_64_1, stR0_57_64_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_57_64 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_57_64 ++ LWL_57_64) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_57_64 ++ XZ_57_64) 0 := by
  rw [evL0_57_64, evR0_57_64]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
