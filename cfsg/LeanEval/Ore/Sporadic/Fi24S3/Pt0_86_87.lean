module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_86_87
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL0_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 0 []) (qL0_86_87.getD 1 0) = qL0_86_87.getD 0 0 := by decide +kernel

theorem stL0_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 1 []) (qL0_86_87.getD 2 0) = qL0_86_87.getD 1 0 := by decide +kernel

theorem stR0_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 0 []) (qR0_86_87.getD 1 0) = qR0_86_87.getD 0 0 := by decide +kernel

theorem stR0_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 1 []) (qR0_86_87.getD 2 0) = qR0_86_87.getD 1 0 := by decide +kernel

theorem evL0_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 0 = qL0_86_87.getD 0 0 := by
  have hlen : csL_86_87.length = 2 := by decide +kernel
  have hfl : csL_86_87.flatten = XZ_86_87 ++ LWL_86_87 := by decide +kernel
  have hq : qL0_86_87.getD 2 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_86_87 (fun k => qL0_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL0_86_87_0, stL0_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR0_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 0 = qR0_86_87.getD 0 0 := by
  have hlen : csR_86_87.length = 2 := by decide +kernel
  have hfl : csR_86_87.flatten = G_86_87 ++ XZ_86_87 := by decide +kernel
  have hq : qR0_86_87.getD 2 0 = 0 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_86_87 (fun k => qR0_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR0_86_87_0, stR0_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top0_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 0 = apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 0 := by
  rw [evL0_86_87, evR0_86_87]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
