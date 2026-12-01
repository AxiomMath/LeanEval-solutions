module

public import LeanEval.Ore.Sporadic.MLoc.No3C.Decomp
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeCMain
public import CFSG.Monster.Existence.MilestoneTableOne
public import CFSG.Monster.Existence.AssemblyHS
public import CFSG.Monster.GMS.LeechOddThreeC
public import CFSG.Monster.Existence.TwoB
public import CFSG.YGroups.Y443.Tri.AssemblyLit

/-!
# A 3C element of `MGriess` commutes with no 2A involution

For `k` of order 3, inverted by a 2A-involution `α` with `C(α) ∩ C(k) ≅ Th`, every involution `t`
commuting with `k` lies in `C(α) ∩ C(k)` (`|C(k)| ≤ 3|Th|`, `Decomp`), hence is 2B (GMS
`threeCInvolutions_of`), so `17 ∤ |C(t)|`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.No3C

open CFSG.Monster.GMS CFSG.Monster.Existence CFSG.Blueprint CFSG.Open
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Timmesfeld.SporadicBalance

theorem noTwoA_griess {k α t : MGriess} (hk3 : orderOf k = 3) (hα2 : orderOf α = 2)
    (hαc : Nat.card ↥(Subgroup.centralizer ({α} : Set MGriess)) = 2 * monsterBabyOrder)
    (hαk : α * k * α⁻¹ = k⁻¹)
    (hH : Nonempty (↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess)) ≃* NativeSporadic.Th))
    (ht2 : orderOf t = 2) (htk : k * t = t * k)
    (ht17 : 17 ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set MGriess))) : False := by
  have I := CFSG.YGroups.Y443.gmsInterfaces_MGriess
  have hG := gmsF1Type_MGriess_uncond
  have hex := oddExhaustive_MGriess I
  have hcls : ∀ β : MGriess, orderOf β = 2 →
      Nat.card ↥(Subgroup.centralizer ({β} : Set MGriess)) = 2 * monsterBabyOrder →
      IsConj tGriess β := by
    intro β hβ hβc
    rcases (CFSG.YGroups.Y443.monster_clauses_MGriess).2.1 β hβ with h | h
    · exact h
    · exfalso
      have h2 := (isTwoBCentralizer_MGriess β h).2.2.2.2.1
      rw [hβc] at h2
      norm_num [twoBCentralizerOrder, monsterBabyOrder] at h2
  obtain ⟨e⟩ := hH
  have hαA : IsConj tGriess α := hcls α hα2 hαc
  have hαα : α * α = 1 := by
    have := pow_orderOf_eq_one α
    rwa [hα2, sq] at this
  have hαi : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
  have hkodd : Odd (orderOf k⁻¹) := by rw [orderOf_inv, hk3]; decide
  have hinv' : α * k⁻¹ * α⁻¹ = (k⁻¹)⁻¹ := by
    have := conj_inv (a := k) (b := α)
    rw [hαk, inv_inv] at this
    rw [inv_inv]
    exact this.symm
  have hβA : IsConj tGriess (k⁻¹ * α) := hαA.trans (isConj_mul_of_inverts_odd hinv' hkodd)
  have hαβ : α * (k⁻¹ * α) = k := by
    calc α * (k⁻¹ * α) = α * k⁻¹ * α⁻¹ := by rw [hαi]; group
      _ = k := by rw [hinv', inv_inv]
  have hβne : k⁻¹ * α ≠ α := by
    intro h
    have h1 : k⁻¹ = 1 := mul_right_cancel (h.trans (one_mul α).symm)
    rw [inv_eq_one] at h1
    rw [h1, orderOf_one] at hk3
    omega
  have hodd : Odd (orderOf (α * (k⁻¹ * α))) := by rw [hαβ, hk3]; decide
  have hnbr : k⁻¹ * α ∈ oddNbr tGriess xGriess α := hex α (k⁻¹ * α) hαA hβA hβne hodd
  have hHeq : Subgroup.centralizer ({α} : Set MGriess) ⊓ Subgroup.centralizer ({k⁻¹ * α} : Set MGriess) =
      Subgroup.centralizer ({α} : Set MGriess) ⊓ Subgroup.centralizer ({k} : Set MGriess) := by
    have := centralizer_inf_centralizer_mul_eq α (k⁻¹ * α)
    rwa [hαβ] at this
  have hF : TabMThreeC.InvolutionFacts ↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess)) 92897280 :=
    @TabMThreeC.InvolutionFacts.of_equiv NativeSporadic.Th
      ↥(Subgroup.centralizer ({α} : Set MGriess) ⊓ Subgroup.centralizer ({k} : Set MGriess))
      inferInstance inferInstance e.symm 92897280 TabMThreeC.involutionFacts_Th
  obtain ⟨j, hj, -⟩ := s348_type I.sls I.tableV I.leech I.leechOddPair I.tableIV hG hαA hnbr
  obtain ⟨w, hwB, hY⟩ := oddNbr.exists_isOddPair hαA hnbr
  have hw2 : orderOf w = 2 := (CFSG.Monster.GMS.orderOf_eq_of_isConj hwB).symm.trans hG.2.1
  have hwH : w ∈ Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess) := by
    rw [← hHeq]
    exact hY.mem_inf
  have hcardH : Nat.card ↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess) ⊓ Subgroup.centralizer ({w} : Set MGriess)) = 92897280 :=
    TabMThreeC.card_inf_centralizer_of_involutionFacts hF hwH hw2
  have hcard3 := (s348_card hj hY.mem_inf hwB).2
  have hsub : Subgroup.centralizer ({w} : Set MGriess) ⊓ Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k⁻¹ * α} : Set MGriess) =
      (Subgroup.centralizer ({α} : Set MGriess) ⊓ Subgroup.centralizer ({k} : Set MGriess)) ⊓
        Subgroup.centralizer ({w} : Set MGriess) := by
    rw [← hHeq]
    ext x
    simp only [Subgroup.mem_inf]
    tauto
  rw [hsub, hcardH] at hcard3
  have hj1 : j = 1 := by
    fin_cases j
    · exfalso
      norm_num [oddTypeCard] at hcard3
    · rfl
    · exfalso
      norm_num [oddTypeCard] at hcard3
  rw [hj1] at hj
  have hβ3C : k⁻¹ * α ∈ typeSet tGriess xGriess α .threeC := ⟨hnbr, hj⟩
  -- the cardinality bound `|C(k)| ≤ 3 |Th|` and the decomposition
  have hbound : Nat.card ↥(Subgroup.centralizer ({k} : Set MGriess)) ≤ 3 * 90745943887872000 :=
    centThreeC_MGriess k α hk3 hα2 hαc hαk ⟨e⟩
  have hHcard : Nat.card ↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess)) = 90745943887872000 := by
    rw [Nat.card_congr e.toEquiv]
    exact CFSG.RankThree.PartOne.CTP.card_Th
  have htH := mem_inf_of_involution hk3 hαk (by rw [hHcard]; exact hbound) ht2 htk
  have htH' : t ∈ Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k⁻¹ * α} : Set MGriess) := by rw [hHeq]; exact htH
  have h2B : IsConj xGriess t :=
    (threeCInvolutions_of I hG α (k⁻¹ * α) t hαA hβ3C htH' ht2).1
  exact (isTwoBCentralizer_MGriess t h2B).2.2.2.2.2 ht17

end CFSG.LeanEval.Ore.M.No3C
