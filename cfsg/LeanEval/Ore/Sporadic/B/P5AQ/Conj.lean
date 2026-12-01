module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAWitness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAInputs
public import LeanEval.Ore.Sporadic.B.P5AQ.Fact
public import LeanEval.Ore.Sporadic.B.P5A.HS2U1
public import LeanEval.Ore.Sporadic.B.P5A.Pinned

/-!
# `q0B · hsBFive · q0B⁻¹ = w2(hsAFive, hsBFive)`

Kernel-checked in the 4370-dimensional module (register program `prog`, matrices `LL`, `WW`).
-/

public section

namespace CFSG.LeanEval.Ore.P5AQ

open CFSG.KC.BM (stripMat)
open CFSG.KC.BM.P5AQ (LL WW)

set_option maxRecDepth 100000

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Native
  CFSG.HardMathSupport.Dickson.I271 CFSG.LeanEval.Ore.P5A

theorem prog_eq : prog = max15Prog () ++ [.pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14, .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20] ++ [.pwr 5 2 22, .iv 22 23, .mu 22 20 24, .mu 24 23 25, .iv 18 26, .iv 20 27, .mu 27 18 28, .mu 27 28 29, .mu 18 29 30, .mu 20 30 31, .mu 20 31 32, .mu 18 32 33, .mu 27 33 34, .mu 18 34 35, .mu 20 35 36, .mu 18 36 37, .mu 27 37 38, .mu 18 38 39, .mu 27 39 40, .mu 27 40 41, .mu 18 41 42, .mu 20 42 43, .mu 18 43 44, .mu 20 44 45, .mu 18 45 46, .mu 20 46 47, .mu 20 47 48, .mu 26 48 49, .mu 27 49 50, .mu 27 50 51, .mu 26 51 52, .mu 20 52 53, .mu 26 53 54, .mu 27 54 55, .mu 26 55 56, .mu 27 56 57, .mu 18 57 58, .mu 20 58 59, .mu 20 59 60, .mu 18 60 61, .mu 27 61 62, .mu 27 62 63, .mu 18 63 64] := rfl

theorem extras_eval (r : ℕ → CFSG.Blueprint.NativeSporadic.B) (h1 : r 1 = gOneM) (h2 : r 2 = gTwoM) :
    let f := ([.pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14, .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20] : List Ins).foldl insStepG r
    f 2 = gTwoM ∧ f 18 = hsAFive ∧ f 20 = hsBFive := by
  simp [List.foldl, insStepG, Function.update, h1, h2, sFiveA, hsAFive, hsBFive, yOneFiveA]

theorem word_eval (r : ℕ → CFSG.Blueprint.NativeSporadic.B) (h2 : r 2 = gTwoM)
    (h18 : r 18 = hsAFive) (h20 : r 20 = hsBFive) :
    let f := ([.pwr 5 2 22, .iv 22 23, .mu 22 20 24, .mu 24 23 25, .iv 18 26, .iv 20 27, .mu 27 18 28, .mu 27 28 29, .mu 18 29 30, .mu 20 30 31, .mu 20 31 32, .mu 18 32 33, .mu 27 33 34, .mu 18 34 35, .mu 20 35 36, .mu 18 36 37, .mu 27 37 38, .mu 18 38 39, .mu 27 39 40, .mu 27 40 41, .mu 18 41 42, .mu 20 42 43, .mu 18 43 44, .mu 20 44 45, .mu 18 45 46, .mu 20 46 47, .mu 20 47 48, .mu 26 48 49, .mu 27 49 50, .mu 27 50 51, .mu 26 51 52, .mu 20 52 53, .mu 26 53 54, .mu 27 54 55, .mu 26 55 56, .mu 27 56 57, .mu 18 57 58, .mu 20 58 59, .mu 20 59 60, .mu 18 60 61, .mu 27 61 62, .mu 27 62 63, .mu 18 63 64] : List Ins).foldl insStepG r
    f 25 = q0B * hsBFive * q0B⁻¹ ∧ f 64 = evalW hsAFive hsBFive 1 w2Letters := by
  simp [List.foldl, insStepG, Function.update, h2, h18, h20, q0B, evalW, w2Letters, mul_assoc]

theorem q0B_conj_hsBFive' : q0B * hsBFive * q0B⁻¹ = evalW hsAFive hsBFive 1 w2Letters := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  obtain ⟨e25, e64⟩ : runG prog bA₁ bA₂ 25 = q0B * hsBFive * q0B⁻¹ ∧
      runG prog bA₁ bA₂ 64 = evalW hsAFive hsBFive 1 w2Letters := by
    rw [prog_eq, runG, List.foldl_append, List.foldl_append]
    obtain ⟨a, b, c⟩ := extras_eval ((max15Prog ()).foldl insStepG (progInit bA₁ bA₂)) rfl rfl
    exact word_eval _ a b c
  have v1 : bMat (q0B * hsBFive * q0B⁻¹) = stripMat LL := by
    rw [← e25]; exact hR 0 (by norm_num)
  have v2 : bMat (evalW hsAFive hsBFive 1 w2Letters) = stripMat WW := by
    rw [← e64]; exact hR 1 (by norm_num)
  exact bMat_injective (by rw [v1, v2]; exact facts)

end CFSG.LeanEval.Ore.P5AQ
