module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_10_11
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_10_11_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 0 []) (qL0_10_11.getD 1 0) = qL0_10_11.getD 0 0 := by decide +kernel

theorem stL0_10_11_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 1 []) (qL0_10_11.getD 2 0) = qL0_10_11.getD 1 0 := by decide +kernel

theorem stL0_10_11_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 2 []) (qL0_10_11.getD 3 0) = qL0_10_11.getD 2 0 := by decide +kernel

theorem stL0_10_11_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 3 []) (qL0_10_11.getD 4 0) = qL0_10_11.getD 3 0 := by decide +kernel

theorem stL0_10_11_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 4 []) (qL0_10_11.getD 5 0) = qL0_10_11.getD 4 0 := by decide +kernel

theorem stL0_10_11_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 5 []) (qL0_10_11.getD 6 0) = qL0_10_11.getD 5 0 := by decide +kernel

theorem stL0_10_11_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 6 []) (qL0_10_11.getD 7 0) = qL0_10_11.getD 6 0 := by decide +kernel

theorem stL0_10_11_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 7 []) (qL0_10_11.getD 8 0) = qL0_10_11.getD 7 0 := by decide +kernel

theorem stL0_10_11_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 8 []) (qL0_10_11.getD 9 0) = qL0_10_11.getD 8 0 := by decide +kernel

theorem stL0_10_11_9 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 9 []) (qL0_10_11.getD 10 0) = qL0_10_11.getD 9 0 := by decide +kernel

theorem stL0_10_11_10 : apF (letN CFSG.KD.Fi24Net.NW) (csL_10_11.getD 10 []) (qL0_10_11.getD 11 0) = qL0_10_11.getD 10 0 := by decide +kernel

theorem stR0_10_11_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 0 []) (qR0_10_11.getD 1 0) = qR0_10_11.getD 0 0 := by decide +kernel

theorem stR0_10_11_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 1 []) (qR0_10_11.getD 2 0) = qR0_10_11.getD 1 0 := by decide +kernel

theorem stR0_10_11_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_10_11.getD 2 []) (qR0_10_11.getD 3 0) = qR0_10_11.getD 2 0 := by decide +kernel

theorem evL0_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_10_11 ++ LWL_10_11) 0 = qL0_10_11.getD 0 0 := by
  have hlen : csL_10_11.length = 11 := by decide +kernel
  have hfl : csL_10_11.flatten = XZ_10_11 ++ LWL_10_11 := by decide +kernel
  have hq : qL0_10_11.getD 11 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_10_11 (fun k => qL0_10_11.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_10_11_0, stL0_10_11_1, stL0_10_11_2, stL0_10_11_3, stL0_10_11_4, stL0_10_11_5, stL0_10_11_6, stL0_10_11_7, stL0_10_11_8, stL0_10_11_9, stL0_10_11_10])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (G_10_11 ++ XZ_10_11) 0 = qR0_10_11.getD 0 0 := by
  have hlen : csR_10_11.length = 3 := by decide +kernel
  have hfl : csR_10_11.flatten = G_10_11 ++ XZ_10_11 := by decide +kernel
  have hq : qR0_10_11.getD 3 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_10_11 (fun k => qR0_10_11.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_10_11_0, stR0_10_11_1, stR0_10_11_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_10_11 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_10_11 ++ LWL_10_11) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_10_11 ++ XZ_10_11) 0 := by
  rw [evL0_10_11, evR0_10_11]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
