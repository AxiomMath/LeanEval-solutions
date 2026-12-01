module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_89_88
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_89_88_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 0 []) (qL0_89_88.getD 1 0) = qL0_89_88.getD 0 0 := by decide +kernel

theorem stL0_89_88_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 1 []) (qL0_89_88.getD 2 0) = qL0_89_88.getD 1 0 := by decide +kernel

theorem stL0_89_88_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 2 []) (qL0_89_88.getD 3 0) = qL0_89_88.getD 2 0 := by decide +kernel

theorem stL0_89_88_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_89_88.getD 3 []) (qL0_89_88.getD 4 0) = qL0_89_88.getD 3 0 := by decide +kernel

theorem stR0_89_88_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_88.getD 0 []) (qR0_89_88.getD 1 0) = qR0_89_88.getD 0 0 := by decide +kernel

theorem stR0_89_88_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_89_88.getD 1 []) (qR0_89_88.getD 2 0) = qR0_89_88.getD 1 0 := by decide +kernel

theorem evL0_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_88 ++ LWL_89_88) 0 = qL0_89_88.getD 0 0 := by
  have hlen : csL_89_88.length = 4 := by decide +kernel
  have hfl : csL_89_88.flatten = XZ_89_88 ++ LWL_89_88 := by decide +kernel
  have hq : qL0_89_88.getD 4 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_89_88 (fun k => qL0_89_88.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_89_88_0, stL0_89_88_1, stL0_89_88_2, stL0_89_88_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (G_89_88 ++ XZ_89_88) 0 = qR0_89_88.getD 0 0 := by
  have hlen : csR_89_88.length = 2 := by decide +kernel
  have hfl : csR_89_88.flatten = G_89_88 ++ XZ_89_88 := by decide +kernel
  have hq : qR0_89_88.getD 2 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_89_88 (fun k => qR0_89_88.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_89_88_0, stR0_89_88_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_89_88 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_89_88 ++ LWL_89_88) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_89_88 ++ XZ_89_88) 0 := by
  rw [evL0_89_88, evR0_89_88]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
