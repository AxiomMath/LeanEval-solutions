module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_72_76
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_72_76_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 0 []) (qL0_72_76.getD 1 0) = qL0_72_76.getD 0 0 := by decide +kernel

theorem stL0_72_76_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 1 []) (qL0_72_76.getD 2 0) = qL0_72_76.getD 1 0 := by decide +kernel

theorem stL0_72_76_2 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 2 []) (qL0_72_76.getD 3 0) = qL0_72_76.getD 2 0 := by decide +kernel

theorem stL0_72_76_3 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 3 []) (qL0_72_76.getD 4 0) = qL0_72_76.getD 3 0 := by decide +kernel

theorem stL0_72_76_4 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 4 []) (qL0_72_76.getD 5 0) = qL0_72_76.getD 4 0 := by decide +kernel

theorem stL0_72_76_5 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 5 []) (qL0_72_76.getD 6 0) = qL0_72_76.getD 5 0 := by decide +kernel

theorem stL0_72_76_6 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 6 []) (qL0_72_76.getD 7 0) = qL0_72_76.getD 6 0 := by decide +kernel

theorem stL0_72_76_7 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 7 []) (qL0_72_76.getD 8 0) = qL0_72_76.getD 7 0 := by decide +kernel

theorem stL0_72_76_8 : apF (letN CFSG.KD.Fi24Net.NW) (csL_72_76.getD 8 []) (qL0_72_76.getD 9 0) = qL0_72_76.getD 8 0 := by decide +kernel

theorem stR0_72_76_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 0 []) (qR0_72_76.getD 1 0) = qR0_72_76.getD 0 0 := by decide +kernel

theorem stR0_72_76_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 1 []) (qR0_72_76.getD 2 0) = qR0_72_76.getD 1 0 := by decide +kernel

theorem stR0_72_76_2 : apF (letN CFSG.KD.Fi24Net.NW) (csR_72_76.getD 2 []) (qR0_72_76.getD 3 0) = qR0_72_76.getD 2 0 := by decide +kernel

theorem evL0_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_76 ++ LWL_72_76) 0 = qL0_72_76.getD 0 0 := by
  have hlen : csL_72_76.length = 9 := by decide +kernel
  have hfl : csL_72_76.flatten = XZ_72_76 ++ LWL_72_76 := by decide +kernel
  have hq : qL0_72_76.getD 9 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_72_76 (fun k => qL0_72_76.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_72_76_0, stL0_72_76_1, stL0_72_76_2, stL0_72_76_3, stL0_72_76_4, stL0_72_76_5, stL0_72_76_6, stL0_72_76_7, stL0_72_76_8])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (G_72_76 ++ XZ_72_76) 0 = qR0_72_76.getD 0 0 := by
  have hlen : csR_72_76.length = 3 := by decide +kernel
  have hfl : csR_72_76.flatten = G_72_76 ++ XZ_72_76 := by decide +kernel
  have hq : qR0_72_76.getD 3 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_72_76 (fun k => qR0_72_76.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_72_76_0, stR0_72_76_1, stR0_72_76_2])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_72_76 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_72_76 ++ LWL_72_76) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_72_76 ++ XZ_72_76) 0 := by
  rw [evL0_72_76, evR0_72_76]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
