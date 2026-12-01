module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAWitness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAInputs
public import LeanEval.Ore.Sporadic.B.P5ANn.Normalizer
public import LeanEval.Ore.Sporadic.B.P5A.ProgFrame
public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.Primes.Comm
public import LeanEval.Ore.Sporadic.B.P5AW7_12.Fact

/-!
# Commutator witness for `sFiveA * Rk 7`

`X * C = C * X * G` for the certified matrices `X, C, G` (registers 1254, 2278, 701 of the register
program `prog`), where `G = sFiveA * (w 7)^180` and `w 7 = evalW hsAFive hsBFive q0B (vWords 7)`
(`(w 7)^180 = Rk 7`).  Hence `sFiveA * Rk 7 = ⁅X⁻¹, C⁻¹⁆`.
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5AW7_12

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Monster.B CFSG.Monster.B.Pinned
  CFSG.Monster.B.Primes.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Native CFSG.HardMathSupport.Dickson.I271
  CFSG.LeanEval.Ore.P5A

theorem q22_eval (r : ℕ → NativeSporadic.B) (h2 : r 2 = gTwoM) :
    let f := ([.pwr 14 2 11, .pwr 15 2 12, .pwr 3 1 13, .mu 1 12 14, .mu 14 13 15, .mu 12 12 16, .pwr 12 15 17, .mu 16 17 18, .pwr 9 15 19, .mu 12 19 20, .pwr 5 2 22, .pwr 2 1 23, .pwr 63 2 24, .mu 13 22 25, .mu 25 23 26, .mu 26 24 27, .pwr 45 27 28, .mu 11 11 29, .mu 28 11 30, .mu 28 18 32, .mu 28 20 34] : List Ins).foldl insStepG r
    f 22 = q0B := by
  simp [List.foldl, insStepG, Function.update, h2, q0B]

theorem p5a_regs :
    (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (progInit bA₁ bA₂)) 11 = sFiveA ∧
    (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (progInit bA₁ bA₂)) 18 = hsAFive ∧
    (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (progInit bA₁ bA₂)) 20 = hsBFive ∧
    (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (progInit bA₁ bA₂)) 22 = q0B := by
  rw [CFSG.LeanEval.Ore.P5ANn.prog_eq, List.foldl_append]
  obtain ⟨-, e11, e18, e20, -⟩ := CFSG.LeanEval.Ore.P5ANn.extras_eval
    ((max15Prog ()).foldl insStepG (progInit bA₁ bA₂)) rfl rfl
  exact ⟨e11, e18, e20, q22_eval _ rfl⟩

theorem copies_agree (a b : NativeSporadic.B) :
    ∀ i < 100, copies.foldl insStepG (progInit a b) i = progInit a b i := by
  intro i hi
  have h1 : i ≠ 200 := by omega
  have h2 : i ≠ 201 := by omega
  simp [copies, List.foldl, insStepG, Function.update_apply, h1, h2]

theorem wword_eval (r : ℕ → NativeSporadic.B) (h18 : r 18 = hsAFive) (h20 : r 20 = hsBFive)
    (h22 : r 22 = q0B) (h150 : r 150 = 1) :
    wword.foldl insStepG r 432 = evalW hsAFive hsBFive q0B (vWords.getD 7 []) := by
  simp [wword, List.foldl, insStepG, Function.update, h18, h20, h22, h150, evalW, vWords, mul_assoc]

theorem wrest_eval (r : ℕ → NativeSporadic.B) (h11 : r 11 = sFiveA) (w : NativeSporadic.B)
    (hw : r 432 = w) :
    wrest.foldl insStepG r 700 = w ^ 180 ∧ wrest.foldl insStepG r 701 = sFiveA * w ^ 180 := by
  refine ⟨?_, ?_⟩ <;>
    simp [wrest, List.foldl, insStepG, Function.update, h11, hw, pow_succ, mul_assoc]

theorem eval_regs :
    runG prog bA₁ bA₂ 11 = sFiveA ∧
    runG prog bA₁ bA₂ 700 = (evalW hsAFive hsBFive q0B (vWords.getD 7 [])) ^ 180 ∧
    runG prog bA₁ bA₂ 701 = sFiveA * (evalW hsAFive hsBFive q0B (vWords.getD 7 [])) ^ 180 := by
  have hp := p5a_regs
  have hS1 : ∀ i < 100, (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG
        (copies.foldl insStepG (progInit bA₁ bA₂))) i =
      (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (progInit bA₁ bA₂)) i :=
    foldl_insStepG_congr 100 _ (by decide) _ _ (copies_agree _ _)
  have hrun : runG prog bA₁ bA₂ = ypart.foldl insStepG (wrest.foldl insStepG (wword.foldl insStepG
      (CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (copies.foldl insStepG (progInit bA₁ bA₂))))) := by
    have : prog = copies ++ CFSG.LeanEval.Ore.P5ANn.prog ++ wword ++ wrest ++ ypart := rfl
    rw [runG, this]
    simp only [List.foldl_append]
  set S1 := CFSG.LeanEval.Ore.P5ANn.prog.foldl insStepG (copies.foldl insStepG (progInit bA₁ bA₂))
    with hS1def
  have s11 : S1 11 = sFiveA := (hS1 11 (by norm_num)).trans hp.1
  have s18 : S1 18 = hsAFive := (hS1 18 (by norm_num)).trans hp.2.1
  have s20 : S1 20 = hsBFive := (hS1 20 (by norm_num)).trans hp.2.2.1
  have s22 : S1 22 = q0B := (hS1 22 (by norm_num)).trans hp.2.2.2
  have w11 : (wword.foldl insStepG S1) 11 = sFiveA := by
    rw [foldl_insStepG_of_ne _ _ (by decide)]; exact s11
  have w18 : (wword.foldl insStepG S1) 18 = hsAFive := by
    rw [foldl_insStepG_of_ne _ _ (by decide)]; exact s18
  have s150 : S1 150 = 1 := by
    rw [hS1def, foldl_insStepG_of_ne _ _ (by decide), foldl_insStepG_of_ne _ _ (by decide)]
    simp [progInit]
  have wW := wword_eval S1 s18 s20 s22 s150
  obtain ⟨r5, rG⟩ := wrest_eval (wword.foldl insStepG S1) w11 _ wW
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · rw [foldl_insStepG_of_ne _ _ (by decide), foldl_insStepG_of_ne _ _ (by decide)]
    exact w11
  · rw [foldl_insStepG_of_ne _ _ (by decide)]; exact r5
  · rw [foldl_insStepG_of_ne _ _ (by decide)]; exact rG

open CFSG.KC.BM (stripMat) in
/-- **Witness**: `sFiveA * Rk 7 ^ 12` is a commutator. -/
theorem wit : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 12 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  obtain ⟨-, -, eG⟩ := eval_regs
  have vG : bMat (runG prog bA₁ bA₂ 701) = stripMat _ := hR 2 (by norm_num)
  have vX : bMat (runG prog bA₁ bA₂ 1254) = stripMat _ := hR 3 (by norm_num)
  have vC : bMat (runG prog bA₁ bA₂ 2278) = stripMat _ := hR 4 (by norm_num)
  have hk : Rk 7 ^ 12 = (evalW hsAFive hsBFive q0B (vWords.getD 7 [])) ^ 180 := by
    simp [Rk, liftExp, ← pow_mul]
  rw [hk, ← eG]
  have key := mem_commutatorSet_of_mul_eq_inv (a := runG prog bA₁ bA₂ 1254)
    (b := runG prog bA₁ bA₂ 2278) (w := runG prog bA₁ bA₂ 701)
    (bMat_injective (by rw [map_mul, map_mul, map_mul, vX, vC, vG]; exact facts))
  exact key

end CFSG.LeanEval.Ore.P5AW7_12
