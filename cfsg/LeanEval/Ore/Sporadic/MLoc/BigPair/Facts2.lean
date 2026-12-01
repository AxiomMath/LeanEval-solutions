module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
public import CFSG.Monster.Existence.Census.TwoClasses

/-!
# `Gmat`: no involution commutes with an element of order 19 (resp. 29, 59, 71)

Every involution is 2A (`|C| = 2·|B|`) or 2B (`|C| = twoBCentralizerOrder`); `q` divides neither.
`F2B19`: no 2B-involution commutes with an element of order 19.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated CFSG.Open CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- an element commuting with `t` has order dividing `|C(t)|` -/
theorem orderOf_dvd_card_cent {t z : Gmat} (h : t * z = z * t) :
    orderOf z ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) := by
  have hz : z ∈ Subgroup.centralizer ({t} : Set Gmat) :=
    Subgroup.mem_centralizer_singleton_iff.2 h.symm
  have := orderOf_dvd_natCard (⟨z, hz⟩ : ↥(Subgroup.centralizer ({t} : Set Gmat)))
  simpa using this

theorem card_cent_of_conj_x {t : Gmat} (h : IsConj xGmat t) :
    Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) = twoBCentralizerOrder := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc, natCard_centralizer_conj']
  exact MonsterElevenLocal.natCard_cent_xGmat

theorem card_cent_of_conj_t {t : Gmat} (h : IsConj tGmat t) :
    Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) = 2 * monsterBabyOrder := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc, natCard_centralizer_conj']
  exact MonsterFiveGmat.natCard_centralizer_tGmat

theorem noInvolCommute_of_not_dvd {q : ℕ} (hq : q.Prime)
    (h1 : ¬ q ∣ twoBCentralizerOrder) (h2 : ¬ q ∣ 2 * monsterBabyOrder) :
    ∀ t z : Gmat, orderOf t = 2 → orderOf z = q → t * z ≠ z * t := by
  intro t z ht hz hc
  have hd := orderOf_dvd_card_cent hc
  rw [hz] at hd
  rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes t ht with h | h
  · rw [card_cent_of_conj_x h] at hd; exact h1 hd
  · rw [card_cent_of_conj_t h] at hd; exact h2 hd

theorem noInvolCommute_Gmat_29 :
    ∀ t z : Gmat, orderOf t = 2 → orderOf z = 29 → t * z ≠ z * t :=
  noInvolCommute_of_not_dvd (by norm_num)
    (by norm_num [twoBCentralizerOrder]) (by norm_num [monsterBabyOrder])

theorem noInvolCommute_Gmat_41 :
    ∀ t z : Gmat, orderOf t = 2 → orderOf z = 41 → t * z ≠ z * t :=
  noInvolCommute_of_not_dvd (by norm_num)
    (by norm_num [twoBCentralizerOrder]) (by norm_num [monsterBabyOrder])

theorem noInvolCommute_Gmat_59 :
    ∀ t z : Gmat, orderOf t = 2 → orderOf z = 59 → t * z ≠ z * t :=
  noInvolCommute_of_not_dvd (by norm_num)
    (by norm_num [twoBCentralizerOrder]) (by norm_num [monsterBabyOrder])

theorem noInvolCommute_Gmat_71 :
    ∀ t z : Gmat, orderOf t = 2 → orderOf z = 71 → t * z ≠ z * t :=
  noInvolCommute_of_not_dvd (by norm_num)
    (by norm_num [twoBCentralizerOrder]) (by norm_num [monsterBabyOrder])

/-- F2B(19): `19 ∤ |C(2B)|`, so no 2B-involution commutes with an element of order 19 -/
theorem not_commute_twoB_order19 {t z : Gmat} (ht : IsConj xGmat t) (hz : orderOf z = 19) :
    t * z ≠ z * t := by
  intro hc
  have hd := orderOf_dvd_card_cent hc
  rw [hz, card_cent_of_conj_x ht] at hd
  revert hd; norm_num [twoBCentralizerOrder]

end CFSG.LeanEval.Ore.M.BigPair
