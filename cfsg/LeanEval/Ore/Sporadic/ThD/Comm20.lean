module

public import LeanEval.Ore.Sporadic.ThD.Cover
public import LeanEval.Ore.Sporadic.ThD.CommKit
public import LeanEval.Ore.Sporadic.Th.ABOrd

/-!
# Th, Ore: `comm_20a`

`w = ⁅x, y⁆` (words in `a`, `b` found by GAP, 4b0d4149; order 20 by a kernel check in the packed model) is a
commutator of order 20; `20a` is the only class of order 20, so `reps 29` is conjugate to it.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Max3.AllConj

@[expose] def x_w20 : List ℕ := [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1]
@[expose] def y_w20 : List ℕ := [2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1]

theorem ck20_w20 : CFSG.LeanEval.Ore.Th5.ck20 (commWord x_w20 y_w20) = true := by decide +kernel

theorem orderOf_w20 : orderOf (abProd (commWord x_w20 y_w20)) = 20 :=
  CFSG.LeanEval.Ore.Th5.orderOf_abProd_of_ck20 ck20_w20

theorem comm_20a_aux : reps 29 ∈ commutatorSet ThG := by
  obtain ⟨X, Y, hXY⟩ := abProd_commWord_mem x_w20 y_w20
  set W := abProd (commWord x_w20 y_w20) with hW
  have hg : thEquivJ.symm W ∈ commutatorSet ThG :=
    ⟨thEquivJ.symm X, thEquivJ.symm Y, by rw [← hXY, map_commutatorElement]⟩
  obtain ⟨i, hi⟩ := reps_cover (thEquivJ.symm W)
  have hord : ord i = 20 := by
    rw [← reps_order, ← orderOf_eq_of_isConj hi, ← orderOf_thEquivJ, MulEquiv.apply_symm_apply, hW,
      orderOf_w20]
  have key : ∀ j : Fin 48, ord j = 20 → j = 29 := by decide
  have hi29 : i = 29 := key i hord
  subst hi29
  exact mem_commutatorSet_of_isConj hi hg

end CFSG.LeanEval.Ore.ThD
