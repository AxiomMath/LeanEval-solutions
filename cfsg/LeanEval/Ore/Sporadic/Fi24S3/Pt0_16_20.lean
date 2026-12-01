module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_16_20
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 0 []) (qL0_16_20.getD 1 0) = qL0_16_20.getD 0 0 := by decide +kernel

theorem stL0_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 1 []) (qL0_16_20.getD 2 0) = qL0_16_20.getD 1 0 := by decide +kernel

theorem stL0_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 2 []) (qL0_16_20.getD 3 0) = qL0_16_20.getD 2 0 := by decide +kernel

theorem stL0_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 3 []) (qL0_16_20.getD 4 0) = qL0_16_20.getD 3 0 := by decide +kernel

theorem stL0_16_20_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 4 []) (qL0_16_20.getD 5 0) = qL0_16_20.getD 4 0 := by decide +kernel

theorem stL0_16_20_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 5 []) (qL0_16_20.getD 6 0) = qL0_16_20.getD 5 0 := by decide +kernel

theorem stL0_16_20_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 6 []) (qL0_16_20.getD 7 0) = qL0_16_20.getD 6 0 := by decide +kernel

theorem stL0_16_20_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 7 []) (qL0_16_20.getD 8 0) = qL0_16_20.getD 7 0 := by decide +kernel

theorem stL0_16_20_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_16_20.getD 8 []) (qL0_16_20.getD 9 0) = qL0_16_20.getD 8 0 := by decide +kernel

theorem stR0_16_20_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 0 []) (qR0_16_20.getD 1 0) = qR0_16_20.getD 0 0 := by decide +kernel

theorem stR0_16_20_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 1 []) (qR0_16_20.getD 2 0) = qR0_16_20.getD 1 0 := by decide +kernel

theorem stR0_16_20_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 2 []) (qR0_16_20.getD 3 0) = qR0_16_20.getD 2 0 := by decide +kernel

theorem stR0_16_20_3 : apF (letN CFSG.KD.Fi24Net.NW) (csR_16_20.getD 3 []) (qR0_16_20.getD 4 0) = qR0_16_20.getD 3 0 := by decide +kernel

theorem evL0_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 0 = qL0_16_20.getD 0 0 := by
  have hlen : csL_16_20.length = 9 := by decide +kernel
  have hfl : csL_16_20.flatten = XZ_16_20 ++ LWL_16_20 := by decide +kernel
  have hq : qL0_16_20.getD 9 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_16_20 (fun k => qL0_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_16_20_0, stL0_16_20_1, stL0_16_20_2, stL0_16_20_3, stL0_16_20_4, stL0_16_20_5, stL0_16_20_6, stL0_16_20_7, stL0_16_20_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 0 = qR0_16_20.getD 0 0 := by
  have hlen : csR_16_20.length = 4 := by decide +kernel
  have hfl : csR_16_20.flatten = G_16_20 ++ XZ_16_20 := by decide +kernel
  have hq : qR0_16_20.getD 4 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_16_20 (fun k => qR0_16_20.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_16_20_0, stR0_16_20_1, stR0_16_20_2, stR0_16_20_3])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_16_20 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_16_20 ++ LWL_16_20) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_16_20 ++ XZ_16_20) 0 := by
  rw [evL0_16_20, evR0_16_20]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
