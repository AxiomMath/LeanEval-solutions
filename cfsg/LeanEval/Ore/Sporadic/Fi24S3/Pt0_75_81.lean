module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_75_81
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_75_81_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 0 []) (qL0_75_81.getD 1 0) = qL0_75_81.getD 0 0 := by decide +kernel

theorem stL0_75_81_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 1 []) (qL0_75_81.getD 2 0) = qL0_75_81.getD 1 0 := by decide +kernel

theorem stL0_75_81_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 2 []) (qL0_75_81.getD 3 0) = qL0_75_81.getD 2 0 := by decide +kernel

theorem stL0_75_81_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 3 []) (qL0_75_81.getD 4 0) = qL0_75_81.getD 3 0 := by decide +kernel

theorem stL0_75_81_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 4 []) (qL0_75_81.getD 5 0) = qL0_75_81.getD 4 0 := by decide +kernel

theorem stL0_75_81_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 5 []) (qL0_75_81.getD 6 0) = qL0_75_81.getD 5 0 := by decide +kernel

theorem stL0_75_81_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 6 []) (qL0_75_81.getD 7 0) = qL0_75_81.getD 6 0 := by decide +kernel

theorem stL0_75_81_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_75_81.getD 7 []) (qL0_75_81.getD 8 0) = qL0_75_81.getD 7 0 := by decide +kernel

theorem stR0_75_81_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 0 []) (qR0_75_81.getD 1 0) = qR0_75_81.getD 0 0 := by decide +kernel

theorem stR0_75_81_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 1 []) (qR0_75_81.getD 2 0) = qR0_75_81.getD 1 0 := by decide +kernel

theorem stR0_75_81_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 2 []) (qR0_75_81.getD 3 0) = qR0_75_81.getD 2 0 := by decide +kernel

theorem stR0_75_81_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_75_81.getD 3 []) (qR0_75_81.getD 4 0) = qR0_75_81.getD 3 0 := by decide +kernel

theorem evL0_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_75_81 ++ LWL_75_81) 0 = qL0_75_81.getD 0 0 := by
  have hlen : csL_75_81.length = 8 := by decide +kernel
  have hfl : csL_75_81.flatten = XZ_75_81 ++ LWL_75_81 := by decide +kernel
  have hq : qL0_75_81.getD 8 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_75_81 (fun k => qL0_75_81.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_75_81_0, stL0_75_81_1, stL0_75_81_2, stL0_75_81_3, stL0_75_81_4, stL0_75_81_5, stL0_75_81_6, stL0_75_81_7])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (G_75_81 ++ XZ_75_81) 0 = qR0_75_81.getD 0 0 := by
  have hlen : csR_75_81.length = 4 := by decide +kernel
  have hfl : csR_75_81.flatten = G_75_81 ++ XZ_75_81 := by decide +kernel
  have hq : qR0_75_81.getD 4 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_75_81 (fun k => qR0_75_81.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_75_81_0, stR0_75_81_1, stR0_75_81_2, stR0_75_81_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_75_81 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_75_81 ++ LWL_75_81) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_75_81 ++ XZ_75_81) 0 := by
  rw [evL0_75_81, evR0_75_81]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
