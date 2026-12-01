module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_86_87
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL1_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 0 []) (qL1_86_87.getD 1 0) = qL1_86_87.getD 0 0 := by decide +kernel

theorem stL1_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 1 []) (qL1_86_87.getD 2 0) = qL1_86_87.getD 1 0 := by decide +kernel

theorem stR1_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 0 []) (qR1_86_87.getD 1 0) = qR1_86_87.getD 0 0 := by decide +kernel

theorem stR1_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 1 []) (qR1_86_87.getD 2 0) = qR1_86_87.getD 1 0 := by decide +kernel

theorem evL1_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 305530 = qL1_86_87.getD 0 0 := by
  have hlen : csL_86_87.length = 2 := by decide +kernel
  have hfl : csL_86_87.flatten = XZ_86_87 ++ LWL_86_87 := by decide +kernel
  have hq : qL1_86_87.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_86_87 (fun k => qL1_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL1_86_87_0, stL1_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR1_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 305530 = qR1_86_87.getD 0 0 := by
  have hlen : csR_86_87.length = 2 := by decide +kernel
  have hfl : csR_86_87.flatten = G_86_87 ++ XZ_86_87 := by decide +kernel
  have hq : qR1_86_87.getD 2 0 = 305530 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_86_87 (fun k => qR1_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR1_86_87_0, stR1_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top1_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 305530 = apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 305530 := by
  rw [evL1_86_87, evR1_86_87]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
