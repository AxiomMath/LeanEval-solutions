module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAWitness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAInputs
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveHS
public import LeanEval.Ore.Sporadic.B.P5ANn.Fact

/-!
# A normalising word `n` for `⟨sFiveA⟩` centralising `E = ⟨hsAFive, hsBFive⟩`

`nFiveA := (gOneM^3 * gTwoM^5 * gOneM^2 * gTwoM^63)^45` (order 4 mod `⟨t⟩`, found in GAP) satisfies
`n t n⁻¹ = t²`, `n hsAFive = hsAFive n`, `n hsBFive = hsBFive n`; the identities are kernel-checked
in the 4370-dimensional module.
-/

public section

namespace CFSG.LeanEval.Ore.P5ANn

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Native
  CFSG.HardMathSupport.Dickson.I271

/-- the normalising word -/
@[expose] noncomputable def nFiveA : CFSG.Blueprint.NativeSporadic.B :=
  (gOneM ^ 3 * gTwoM ^ 5 * gOneM ^ 2 * gTwoM ^ 63) ^ 45

theorem prog_eq : prog = max15Prog () ++ [.pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14,
    .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20,
    .pwr 5 2 22, .pwr 2 1 23, .pwr 63 2 24, .mu 13 22 25, .mu 25 23 26, .mu 26 24 27,
    .pwr 45 27 28, .mu 11 11 29, .mu 28 11 30, .mu 28 18 32, .mu 28 20 34] := rfl

theorem extras_eval (r : ℕ → CFSG.Blueprint.NativeSporadic.B) (h1 : r 1 = gOneM) (h2 : r 2 = gTwoM) :
    let f := ([.pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14,
    .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20,
    .pwr 5 2 22, .pwr 2 1 23, .pwr 63 2 24, .mu 13 22 25, .mu 25 23 26, .mu 26 24 27,
    .pwr 45 27 28, .mu 11 11 29, .mu 28 11 30, .mu 28 18 32, .mu 28 20 34] : List Ins).foldl insStepG r
    f 28 = nFiveA ∧ f 11 = sFiveA ∧ f 18 = hsAFive ∧ f 20 = hsBFive ∧ f 22 = gTwoM ^ 5 := by
  simp [List.foldl, insStepG, Function.update, h1, h2, nFiveA, sFiveA, hsAFive, hsBFive, yOneFiveA]

theorem nFiveA_spec :
    nFiveA * sFiveA = sFiveA ^ 2 * nFiveA ∧ nFiveA * hsAFive = hsAFive * nFiveA ∧
      nFiveA * hsBFive = hsBFive * nFiveA := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  obtain ⟨e28, e11, e18, e20, e22⟩ : runG prog bA₁ bA₂ 28 = nFiveA ∧ runG prog bA₁ bA₂ 11 = sFiveA ∧
      runG prog bA₁ bA₂ 18 = hsAFive ∧ runG prog bA₁ bA₂ 20 = hsBFive ∧
      runG prog bA₁ bA₂ 22 = gTwoM ^ 5 := by
    rw [prog_eq, runG, List.foldl_append]
    exact extras_eval _ rfl rfl
  have vN : bMat nFiveA = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.N := by
    rw [← e28]; exact hR 0 (by norm_num)
  have vT : bMat sFiveA = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.T := by
    rw [← e11]; exact hR 1 (by norm_num)
  have vA : bMat hsAFive = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.A := by
    rw [← e18]; exact hR 2 (by norm_num)
  have vB : bMat hsBFive = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.B := by
    rw [← e20]; exact hR 3 (by norm_num)
  obtain ⟨f1, f2, f3⟩ := facts
  refine ⟨bMat_injective ?_, bMat_injective ?_, bMat_injective ?_⟩
  · rw [map_mul, map_mul, map_pow, vN, vT]; exact f1
  · rw [map_mul, map_mul, vN, vA]; exact f2
  · rw [map_mul, map_mul, vN, vB]; exact f3

theorem nFiveA_comm_gTwoM_pow_five : nFiveA * gTwoM ^ 5 = gTwoM ^ 5 * nFiveA := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  obtain ⟨e28, e22⟩ : runG prog bA₁ bA₂ 28 = nFiveA ∧ runG prog bA₁ bA₂ 22 = gTwoM ^ 5 := by
    rw [prog_eq, runG, List.foldl_append]
    have := extras_eval _ rfl rfl
    exact ⟨this.1, this.2.2.2.2⟩
  have vN : bMat nFiveA = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.N := by
    rw [← e28]; exact hR 0 (by norm_num)
  have vQ : bMat (gTwoM ^ 5) = CFSG.KC.BM.stripMat CFSG.KC.BM.P5ANn.v65 := by
    rw [← e22]; exact hR 8 (by norm_num)
  refine bMat_injective ?_
  rw [map_mul, map_mul, vN, vQ]; exact facts_Q

end CFSG.LeanEval.Ore.P5ANn
