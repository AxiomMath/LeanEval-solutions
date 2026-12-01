module

public import LeanEval.Ore.Sporadic.MLoc.No3C.Griess
public import LeanEval.Ore.Sporadic.MLoc.CgL3rootDefs
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit
public import CFSG.Monster.Tri.GmatF1Type
public import LeanEval.Ore.Sporadic.MLoc.Exist

/-!
# `No3CinCgen`: a 3C element of `M` commutes with no 2A involution

Transport of `noTwoA_griess` along `Gmat ≃* MGriess` (conjugation by `c` followed by `eG.symm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Dickson.I271

theorem no3CinCgen : No3CinCgen := by
  intro y hy ho hconj
  by_cases hex : ∃ t, Is3C t
  swap
  · have h1 : t3C = 1 := by
      unfold t3C pick; rw [dif_neg hex]
    rw [h1, isConj_one_right] at hconj
    rw [hconj, orderOf_one] at ho
    omega
  have hs : Is3C t3C := pick_spec hex
  obtain ⟨hk3, α, hα2, hαc, hαt, ⟨e⟩⟩ := hs
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  let E : Gmat ≃* MGriess := (MulAut.conj c).trans eG.symm
  have hEk : E t3C = eG.symm y := by
    simp only [E, MulEquiv.trans_apply, MulAut.conj_apply]
    rw [hc]
  have hty : tGmat * y = y * tGmat := (Subgroup.mem_centralizer_singleton_iff.1 hy).symm
  refine No3C.noTwoA_griess (k := E t3C) (α := E α) (t := eG.symm tGmat) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [MulEquiv.orderOf_eq]; exact hk3
  · rw [MulEquiv.orderOf_eq]; exact hα2
  · rw [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.card_centralizer_mulEquiv_apply]; exact hαc
  · have := congrArg E hαt
    simpa using this
  · obtain ⟨f⟩ := tabMThree_mulEquiv_inf E α t3C
    exact ⟨f.symm.trans e⟩
  · rw [MulEquiv.orderOf_eq]; exact CFSG.Monster.Tri.orderOf_tGmat
  · rw [hEk, ← map_mul, ← map_mul, hty]
  · rw [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.card_centralizer_mulEquiv_apply,
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.natCard_centralizer_tStar]
    norm_num [monsterBabyOrder]

end CFSG.LeanEval.Ore.M
