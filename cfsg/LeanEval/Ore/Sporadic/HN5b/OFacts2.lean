module

public import LeanEval.Ore.Sporadic.HN5b.OFacts
public import LeanEval.Ore.Sporadic.HN5b.OOrb
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! `OrbFacts` for the orbit `Ω₂`: assembled from the kernel checks. -/

public section

namespace Om

open CFSG.KC CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.Benes FixKit

set_option maxRecDepth 100000

theorem hz_tab {R n : Nat} (h : R >>> (32 * n) = 0) :
    ∀ r, n ≤ r → r < 2 ^ 21 → ∀ b < 21, R.testBit (32 * r + (32 * 0 + b)) = false := by
  intro r hr _ b hb
  have := Nat.testBit_shiftRight (x := R) (i := 32 * n) (j := 32 * r + (32 * 0 + b) - 32 * n)
  rw [h, show 32 * n + (32 * r + (32 * 0 + b) - 32 * n) = 32 * r + (32 * 0 + b) by omega] at this
  rw [← this]; simp

theorem alpha_high : Om.alpha >>> (32 * 1539000) = 0 := by decide +kernel
theorem beta_high : Om.beta >>> (32 * 1539000) = 0 := by decide +kernel
theorem tau_high : Om.tau >>> (32 * 1539000) = 0 := by decide +kernel

theorem good_NA : Good 21 1539000 NA0 :=
  (net_good (by decide) (by decide) (hz_tab alpha_high) netA_ok).1
theorem good_NB : Good 21 1539000 NB0 :=
  (net_good (by decide) (by decide) (hz_tab beta_high) netB_ok).1
theorem good_NT : Good 21 1539000 NT0 :=
  (net_good (by decide) (by decide) (hz_tab tau_high) netT_ok).1

end Om
