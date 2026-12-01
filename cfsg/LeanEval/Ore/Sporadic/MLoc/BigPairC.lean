module

public import LeanEval.Ore.Sporadic.MLoc.BigPairB
public import LeanEval.Ore.Sporadic.MLoc.Exist

/-!
# 2A·2A products in `Gmat` have order at most six

From the corpus 2A-graph data of the Monster (`cl_lit_monster_existence_griess_conway`) transported along
`eG : MGriess ≃* Gmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint CFSG.Open
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

theorem card_cent_conj_tGmat {α : Gmat} (h : IsConj tGmat α) :
    Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat)) = 2 * monsterBabyOrder := by
  obtain ⟨w, hw⟩ := isConj_iff.1 h
  rw [← hw]
  have hm := CFSG.EvenSporadicStandard.Solomon78.card_centralizer_map (MulAut.conj w) tGmat
  have : (MulAut.conj w) tGmat = w * tGmat * w⁻¹ := by simp [MulAut.conj_apply]
  rw [this] at hm
  rw [hm]; exact natCard_centralizer_tStar

theorem two_A_product_le_six : ∀ α β : Gmat, IsConj tGmat α → IsConj tGmat β → orderOf (α * β) ≤ 6 := by
  obtain ⟨⟨-, -, -, -⟩, a, z, ha2, hz2, hnaz, hall, hA, hZ, hgraph⟩ :=
    CFSG.Milestones.cl_lit_monster_existence_griess_conway
  obtain ⟨-, c, -, -, -, -, hord, hcov, -⟩ := hgraph
  have hconjA : ∀ α : Gmat, IsConj tGmat α → IsConj a (eG.symm α) := by
    intro α hα
    have ho : orderOf α = 2 := by
      obtain ⟨w, hw⟩ := isConj_iff.1 hα
      rw [← hw]
      have := orderOf_injective (MulAut.conj w).toMonoidHom (MulAut.conj w).injective tGmat
      simpa [MulAut.conj_apply, CFSG.Monster.Tri.orderOf_tGmat] using this
    have ho' : orderOf (eG.symm α) = 2 := by rw [MulEquiv.orderOf_eq]; exact ho
    rcases hall _ ho' with h | h
    · exact h
    · exfalso
      have h1 := (hZ _ h).2.2.2.2.1
      have h2 : Nat.card ↥(Subgroup.centralizer ({eG.symm α} : Set MGriess)) = 2 * monsterBabyOrder := by
        rw [← card_cent_conj_tGmat hα]
        have := CFSG.EvenSporadicStandard.Solomon78.card_centralizer_map eG.symm α
        exact this
      rw [h1] at h2
      unfold twoBCentralizerOrder monsterBabyOrder at h2
      norm_num at h2
  intro α β hα hβ
  have hα' := hconjA α hα
  have hβ' := hconjA β hβ
  obtain ⟨i, hi⟩ := hcov _ _ hα' hβ'
  have h1 : orderOf (eG.symm α * eG.symm β) = suborbitClassOrder i := by
    rw [← hord i]
    exact CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_eq_of_isConj' hi
  have h2 : orderOf (α * β) = orderOf (eG.symm α * eG.symm β) := by
    rw [← map_mul, MulEquiv.orderOf_eq]
  rw [h2, h1]
  fin_cases i <;> simp [suborbitClassOrder]

end CFSG.LeanEval.Ore.M
