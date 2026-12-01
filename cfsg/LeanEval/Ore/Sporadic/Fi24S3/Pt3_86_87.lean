module

public import LeanEval.Ore.Sporadic.Fi24S3.Dat_86_87
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore.Fi24K CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt

set_option Elab.async false
set_option maxRecDepth 100000

theorem stL3_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 0 []) (qL3_86_87.getD 1 0) = qL3_86_87.getD 0 0 := by decide +kernel

theorem stL3_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csL_86_87.getD 1 []) (qL3_86_87.getD 2 0) = qL3_86_87.getD 1 0 := by decide +kernel

theorem stR3_86_87_0 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 0 []) (qR3_86_87.getD 1 0) = qR3_86_87.getD 0 0 := by decide +kernel

theorem stR3_86_87_1 : apF (letN CFSG.KD.Fi24Net.NW) (csR_86_87.getD 1 []) (qR3_86_87.getD 2 0) = qR3_86_87.getD 1 0 := by decide +kernel

theorem evL3_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 221549 = qL3_86_87.getD 0 0 := by
  have hlen : csL_86_87.length = 2 := by decide +kernel
  have hfl : csL_86_87.flatten = XZ_86_87 ++ LWL_86_87 := by decide +kernel
  have hq : qL3_86_87.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csL_86_87 (fun k => qL3_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stL3_86_87_0, stL3_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem evR3_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 221549 = qR3_86_87.getD 0 0 := by
  have hlen : csR_86_87.length = 2 := by decide +kernel
  have hfl : csR_86_87.flatten = G_86_87 ++ XZ_86_87 := by decide +kernel
  have hq : qR3_86_87.getD 2 0 = 221549 := by decide +kernel
  have h := apF_flatten_steps (letN CFSG.KD.Fi24Net.NW) csR_86_87 (fun k => qR3_86_87.getD k 0) (by
    intro k hk
    rw [hlen] at hk
    interval_cases k
    exacts [stR3_86_87_0, stR3_86_87_1])
  rw [hlen, hq, hfl] at h
  exact h

theorem top3_86_87 : apF (letN CFSG.KD.Fi24Net.NW) (XZ_86_87 ++ LWL_86_87) 221549 = apF (letN CFSG.KD.Fi24Net.NW) (G_86_87 ++ XZ_86_87) 221549 := by
  rw [evL3_86_87, evR3_86_87]
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S3
