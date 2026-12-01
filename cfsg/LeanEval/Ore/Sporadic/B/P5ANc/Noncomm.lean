module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAWitness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAInputs
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveHS
public import LeanEval.Ore.Sporadic.B.P5ANc.Fact

/-!
# `(gTwoM ^ 5) ^ 7 = gTwoM ^ 35` does not commute with `hsAFive`

Kernel certificate: the commutator `⁅gTwoM ^ 35, hsAFive⁆ ≠ 1` in the 4370-dimensional module.
-/

public section

namespace CFSG.LeanEval.Ore.P5ANc

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Native
  CFSG.HardMathSupport.Dickson.I271

theorem prog_eq : prog = max15Prog () ++ [.pwr 15 2 11, .pwr 3 1 12, .mu 1 11 13, .mu 13 12 14,
    .mu 11 11 15, .pwr 12 14 16, .mu 15 16 17, .pwr 35 2 18, .iv 18 21, .iv 17 22,
    .mu 18 17 19, .mu 19 21 23, .mu 23 22 24] := rfl

theorem extras_24 (r : ℕ → CFSG.Blueprint.NativeSporadic.B) (h1 : r 1 = gOneM) (h2 : r 2 = gTwoM) :
    ([.pwr 15 2 11, .pwr 3 1 12, .mu 1 11 13, .mu 13 12 14,
    .mu 11 11 15, .pwr 12 14 16, .mu 15 16 17, .pwr 35 2 18, .iv 18 21, .iv 17 22,
    .mu 18 17 19, .mu 19 21 23, .mu 23 22 24] : List Ins).foldl insStepG r 24 =
    ((gTwoM ^ 35 * hsAFive) * (gTwoM ^ 35)⁻¹) * hsAFive⁻¹ := by
  simp [List.foldl, insStepG, Function.update, h1, h2, hsAFive, yOneFiveA]

theorem runG_prog_24 : runG prog bA₁ bA₂ 24 =
    ((gTwoM ^ 35 * hsAFive) * (gTwoM ^ 35)⁻¹) * hsAFive⁻¹ := by
  rw [prog_eq, runG, List.foldl_append]
  exact extras_24 _ rfl rfl

theorem commutator_ne_one : ((gTwoM ^ 35 * hsAFive) * (gTwoM ^ 35)⁻¹) * hsAFive⁻¹ ≠ 1 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have v : bMat (runG prog bA₁ bA₂ 24) = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANc.W :=
    hR 0 (by norm_num)
  rw [← runG_prog_24]
  exact ne_one_of_bMat (by rw [v]; exact fact_ne_one)

theorem gTwoM_pow_seven_not_commute_hsAFive :
    (gTwoM ^ 5) ^ 7 * hsAFive ≠ hsAFive * (gTwoM ^ 5) ^ 7 := by
  intro h
  apply commutator_ne_one
  have h' : gTwoM ^ 35 * hsAFive = hsAFive * gTwoM ^ 35 := by
    rw [show (35 : ℕ) = 5 * 7 from rfl, pow_mul]; exact h
  rw [h']
  simp

end CFSG.LeanEval.Ore.P5ANc
