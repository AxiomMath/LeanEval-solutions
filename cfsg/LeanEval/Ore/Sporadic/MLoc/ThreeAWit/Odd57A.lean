module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.Main
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Odd57JT0
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.CommAsm

/-!
# `comm_57` for `a = 1`: pair T0
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord

theorem pairsOK_rep (P : List (ℕ × ℕ)) (h : PairsOK P) (n : ℕ) :
    PairsOK (List.replicate n P).flatten := by
  intro p hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.1 hp
  rw [List.eq_of_mem_replicate hl] at hpl
  exact h p hpl

theorem pow_57PT0 :
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
        (yWordC gw57PT0 gw57PT0_even gw57PT0_lt) ^ 17 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 := by
  apply eG.injective
  rw [map_pow, eG_yMc_yWordC, map_pow, eG_zetaM, pow_one, ← map_pow, ← mElt_flatten_replicate, ← map_pow,
    ← mElt_flatten_replicate]
  have h : mElt (List.replicate 17 (pairsOf gw57PT0)).flatten =
      mElt (List.replicate 17 (pairsOf yVWord)).flatten := by
    have hg : gw57PT0 = CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.gw := rfl
    rw [hg]
    exact MWord.mElt_eq_of_wordLin (pairsOK_rep _ (by decide) _) (pairsOK_rep _ (by decide) _)
      CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftC57a.eqW
  exact congrArg _ h

theorem comm_57_one : ∃ x z : ↥(commutator (YGroup 4 4 2)),
    IsConj (Fi24D.rep 57) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
    yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ 17 =
      zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ 1 :=
  comm_of_words 57 17 1 xw57PT0 zw57PT0 (by decide) (by decide) (by decide) (by decide)
    gw57PT0_even gw57PT0_lt conj_57PT0 pow_57PT0

end CFSG.LeanEval.Ore.M
