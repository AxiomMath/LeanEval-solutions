module

public import LeanEval.Ore.Sporadic.MLoc.C5B.HmatV
public import LeanEval.Ore.Sporadic.MLoc.C5B.HmatG

/-!
# C(5B), Hmat side in Gmat terms: the `v′`-type bound and the transport lemma
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive
  CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Griess CFSG.Monster.GMS

/-- transport of `C(k) ⊓ C(w)` to a centraliser inside `C(xGriess)` -/
theorem exists_cent_transport {G : Type*} [Group G] (e : G ≃* MGriess) (w k : G)
    (hw : IsConj (e w) xGriess) (hkw : k * w = w * k) :
    ∃ k' : cent xGriess, orderOf k' = orderOf k ∧
      Nat.card ↥(Subgroup.centralizer ({k} : Set G) ⊓ Subgroup.centralizer ({w} : Set G)) =
        Nat.card (Subgroup.centralizer ({k'} : Set (cent xGriess))) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hw
  let e' : G ≃* MGriess := e.trans (MulAut.conj c)
  have hew : e' w = xGriess := by
    simp only [e', MulEquiv.trans_apply, MulAut.conj_apply]; exact hc
  have hkx : e' k ∈ Subgroup.centralizer ({xGriess} : Set MGriess) := by
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    rw [← hew, ← map_mul, ← map_mul, hkw]
  refine ⟨⟨e' k, hkx⟩, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe]
    exact (MulEquiv.orderOf_eq e' k)
  · have hcard : Nat.card ↥(Subgroup.centralizer ({k} : Set G) ⊓
        Subgroup.centralizer ({w} : Set G)) =
        Nat.card ↥(Subgroup.centralizer ({e' k} : Set MGriess) ⊓
          Subgroup.centralizer ({xGriess} : Set MGriess)) := by
      refine Nat.card_congr (e'.toEquiv.subtypeEquiv fun x => ?_)
      simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, ← hew, ← map_mul]
      rw [e'.injective.eq_iff, e'.injective.eq_iff]
    rw [hcard]
    exact (CFSG.HardMathSupport.Dickson.Sec6.I1431.card_centralizer_subtype_eq hkx).symm

/-- Under `Gmat = AutO`, a conjugate of `xGmat` corresponds under `griessEquivGmat` to a conjugate of `xGriess`. -/
theorem isConj_equiv_Gmat (hG : Gmat = AutO) (w : Gmat) (hw : IsConj w xGmat) :
    IsConj ((CFSG.YGroups.Y443.griessEquivGmat hG).symm w) xGriess := by
  have hx : IsConj xGmat (CFSG.YGroups.Y443.griessEquivGmat hG xGriess) :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoBGmat.isConj_xGmat_of_twoB
      (CFSG.YGroups.Y443.griessEquivGmat hG) orderOf_xGriess
      (isTwoBCentralizer_MGriess xGriess (IsConj.refl _))
  have h1 := MonoidHom.map_isConj (CFSG.YGroups.Y443.griessEquivGmat hG).symm.toMonoidHom
    (hw.trans hx)
  simpa using h1

/-- Gmat-facing `v′`-type bound -/
theorem card_inf_le_480000_Gmat (h : Co1FiveInputs) (hG : Gmat = AutO)
    (hex : ∃ w0 k0 : Gmat, IsConj w0 xGmat ∧ orderOf k0 = 5 ∧ k0 * w0 = w0 * k0 ∧
      7 ∣ Nat.card ↥(Subgroup.centralizer ({k0} : Set Gmat) ⊓ Subgroup.centralizer ({w0} : Set Gmat)) ∧
      6048000 ≤ Nat.card ↥(Subgroup.centralizer ({k0} : Set Gmat) ⊓
        Subgroup.centralizer ({w0} : Set Gmat)))
    (w k : Gmat) (hw : IsConj w xGmat) (hk5 : orderOf k = 5) (hkw : k * w = w * k)
    (h5 : 5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat))) :
    Nat.card ↥(Subgroup.centralizer ({k} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat)) ≤
      480000 := by
  let e := (CFSG.YGroups.Y443.griessEquivGmat hG).symm
  obtain ⟨w0, k0, hw0, hk0, hk0w0, h70, hge0⟩ := hex
  obtain ⟨k0', hk0'o, hk0'c⟩ := exists_cent_transport e w0 k0 (isConj_equiv_Gmat hG w0 hw0) hk0w0
  obtain ⟨k', hk'o, hk'c⟩ := exists_cent_transport e w k (isConj_equiv_Gmat hG w hw) hkw
  rw [hk'c] at h5 ⊢
  refine card_centralizer_cent_le_of_five_pow h ⟨k0', by rw [hk0'o]; exact hk0, ?_, ?_⟩ k'
    (by rw [hk'o]; exact hk5) h5
  · rw [← hk0'c]; exact h70
  · rw [← hk0'c]; exact hge0

end CFSG.LeanEval.Ore.M.C5B
