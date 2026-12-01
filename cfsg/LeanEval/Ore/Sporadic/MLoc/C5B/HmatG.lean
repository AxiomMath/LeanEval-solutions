module

public import LeanEval.Ore.Sporadic.MLoc.C5B.HmatW
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoBGmat
public import CFSG.HardMathSupport.Dickson.Sec6.I1431SporAux.CentralizerCIsolation
public import CFSG.YGroups.Y443.Tri.AssemblyLit

/-!
# C(5B), Hmat side in Gmat terms: `|C(w) ∩ C(k)| ≤ 6048000` when `7 ∣` its order
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive
  CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Griess CFSG.Monster.GMS

/-- For `k` of order 5 centralising `xGriess` with `7 ∣ |C(k) ∩ C(xGriess)|`, we have `|C(k) ∩ C(xGriess)| ≤ 6048000`. -/
theorem card_inf_le_MGriess (h : Co1FiveInputs) (k : MGriess) (hk5 : orderOf k = 5)
    (hkx : k ∈ Subgroup.centralizer ({xGriess} : Set MGriess))
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set MGriess) ⊓
      Subgroup.centralizer ({xGriess} : Set MGriess))) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set MGriess) ⊓
      Subgroup.centralizer ({xGriess} : Set MGriess)) ≤ 6048000 := by
  have hc := CFSG.HardMathSupport.Dickson.Sec6.I1431.card_centralizer_subtype_eq hkx
  rw [← hc] at h7 ⊢
  refine card_centralizer_cent_le_of_seven h ⟨k, hkx⟩ ?_ h7
  rw [← Subgroup.orderOf_coe]
  exact hk5

/-- Transport of `card_inf_le_MGriess` along an isomorphism `e : G ≃* MGriess`. -/
theorem card_inf_le_of_equiv {G : Type*} [Group G] (h : Co1FiveInputs) (e : G ≃* MGriess)
    (w k : G) (hw : IsConj (e w) xGriess) (hk5 : orderOf k = 5) (hkw : k * w = w * k)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set G) ⊓
      Subgroup.centralizer ({w} : Set G))) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set G) ⊓
      Subgroup.centralizer ({w} : Set G)) ≤ 6048000 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hw
  let e' : G ≃* MGriess := e.trans (MulAut.conj c)
  have hew : e' w = xGriess := by
    simp only [e', MulEquiv.trans_apply, MulAut.conj_apply]; exact hc
  have hcard : Nat.card ↥(Subgroup.centralizer ({k} : Set G) ⊓ Subgroup.centralizer ({w} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({e' k} : Set MGriess) ⊓
        Subgroup.centralizer ({xGriess} : Set MGriess)) := by
    refine Nat.card_congr (e'.toEquiv.subtypeEquiv fun x => ?_)
    simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, ← hew, ← map_mul]
    rw [e'.injective.eq_iff, e'.injective.eq_iff]
  rw [hcard] at h7 ⊢
  refine card_inf_le_MGriess h (e' k) ?_ ?_ h7
  · rw [MulEquiv.orderOf_eq]; exact hk5
  · rw [Subgroup.mem_centralizer_singleton_iff, ← hew, ← map_mul, ← map_mul, hkw]

/-- Gmat-facing form: `w` conjugate to `xGmat`. -/
theorem card_inf_le_Gmat (h : Co1FiveInputs) (hG : Gmat = AutO) (w k : Gmat)
    (hw : IsConj w xGmat) (hk5 : orderOf k = 5) (hkw : k * w = w * k)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat))) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)) ≤ 6048000 := by
  have hx : IsConj xGmat (CFSG.YGroups.Y443.griessEquivGmat hG xGriess) :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoBGmat.isConj_xGmat_of_twoB
      (CFSG.YGroups.Y443.griessEquivGmat hG) orderOf_xGriess
      (isTwoBCentralizer_MGriess xGriess (IsConj.refl _))
  have h1 := MonoidHom.map_isConj (CFSG.YGroups.Y443.griessEquivGmat hG).symm.toMonoidHom
    (hw.trans hx)
  have h2 : IsConj ((CFSG.YGroups.Y443.griessEquivGmat hG).symm w) xGriess := by simpa using h1
  exact card_inf_le_of_equiv h (CFSG.YGroups.Y443.griessEquivGmat hG).symm w k h2 hk5 hkw h7

/-- the same with the corpus proof of the Co1 five-class inputs plugged in -/
theorem card_inf_le_Gmat' (hG : Gmat = AutO) (w k : Gmat)
    (hw : IsConj w xGmat) (hk5 : orderOf k = 5) (hkw : k * w = w * k)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat))) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)) ≤ 6048000 :=
  card_inf_le_Gmat co1FiveInputs hG w k hw hk5 hkw h7

end CFSG.LeanEval.Ore.M.C5B
