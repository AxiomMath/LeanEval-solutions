module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Master
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Seven
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.HOX
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.CoverG
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.V4Conj
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD5
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD3
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id5A.Id0
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id35.Id0

/-!
# C(5B): the Gmat instance of `C5BData`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M.C5B CFSG.HardMathSupport.Dickson.I271.TabMFive

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

/-- The element `gz` has order 5. -/
theorem hz5_gz : orderOf gz = 5 := by
  have := DG.orderOf_z
  have h : DG.z = zG := rfl
  rw [h, ← Subgroup.orderOf_coe] at this
  exact this

/-- `gw wcW` is not the identity. -/
theorem hw1_wc : gw wcW ≠ 1 := by
  intro h
  have h1 : Act DG JS.w (T2.wm T2.Ww) := JS_aw
  have hw : JS.w = 1 := Subtype.ext h
  rw [hw] at h1
  have := Act_unique hω_G (Act_one DG) h1 WFM_idM (by decide +kernel)
  have hneg : T2.wm T2.Ww = negM := by decide +kernel
  rw [hneg] at this
  exact absurd this (by decide +kernel)

/-- `gw c5_vp` centralises `gz`. -/
theorem mem_vp : gw Id.c5_vp ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
  Subgroup.mem_centralizer_singleton_iff.2 gz_comm_vp.symm
/-- `gw c5_v2` centralises `gz`. -/
theorem mem_v2 : gw Id.c5_v2 ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
  Subgroup.mem_centralizer_singleton_iff.2 gz_comm_v2.symm
/-- `gw c5_v12` centralises `gz`. -/
theorem mem_v12 : gw Id.c5_v12 ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
  Subgroup.mem_centralizer_singleton_iff.2 gz_comm_v12.symm

/-- `gw c5_vp` commutes with `gw wcW`. -/
theorem vp_comm_w : gw Id.c5_vp * gw wcW = gw wcW * gw Id.c5_vp := by
  rw [← prodG_vp]; exact (wc_comm_word _).symm

/-- `V4Hyp` holds for the witness `c5_vp`. -/
theorem V4_vp : V4Hyp gz (gw wcW) (gw Id.c5_vp) where
  conj := Id.isConj_vp_xGmat
  sq := by rw [← pow_two]; exact Id.vp_sq
  comm := gz_comm_vp
  five := iso_vp
  lower := by
    have e : Id.c5_vp = xvpW := rfl
    rw [e]; exact card_K_vp

/-- `V4Hyp` holds for the witness `c5_v2`. -/
theorem V4_v2 : V4Hyp gz (gw wcW) (gw Id.c5_v2) where
  conj := isConj_v2_xGmat
  sq := by rw [← pow_two]; exact Id.v2_sq
  comm := gz_comm_v2
  five := by
    have := iso_v2_G
    rwa [card_HG_cent] at this
  lower := by
    have e : Id.c5_v2 = xv2W := rfl
    rw [e]; exact card_K_v2

/-- `V4Hyp` holds for the witness `c5_v12`. -/
theorem V4_v12 : V4Hyp gz (gw wcW) (gw Id.c5_v12) where
  conj := isConj_v12_xGmat
  sq := by rw [← pow_two]; exact Id.v12_sq
  comm := gz_comm_v12
  five := by
    have := iso_v12_G
    rwa [card_HG_cent] at this
  lower := by
    have e : Id.c5_v12 = xv12W := rfl
    rw [e]; exact card_K_v12

/-- `V4Hyp` holds for the product of the `vp` and `v2` witnesses. -/
theorem V4_ab : V4Hyp gz (gw wcW) (gw Id.c5_vp * gw Id.c5_v2) := by
  rw [Id.v12_eq]; exact V4_v12

/-- Conjugate elements have the same order. -/
theorem orderOf_eq_of_isConj {X : Type*} [Group X] {a b : X} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have := MulEquiv.orderOf_eq (MulAut.conj c) a
  rw [MulAut.conj_apply, hc] at this
  exact this.symm

/-- The 5A-datum element `c5_d` is conjugate to `tGmat`. -/
theorem d_conj_tGmat : IsConj (gw Id5A.c5_d) tGmat := by
  refine isConj_iff.2 ⟨gw Id5A.c5_cd, ?_⟩
  have h := Id5A.hcd
  rw [gw_tStarW] at h
  calc gw Id5A.c5_cd * gw Id5A.c5_d * (gw Id5A.c5_cd)⁻¹
      = (tGmat * gw Id5A.c5_cd) * (gw Id5A.c5_cd)⁻¹ := by rw [h]
    _ = tGmat := by group

/-- The element `c5_x5a` is inverted by a 2A-type involution. -/
theorem hI_x5a : InvertedByTwoA (gw Id5A.c5_x5a) := by
  refine ⟨gw Id5A.c5_d, ?_, ?_, ?_⟩
  · rw [orderOf_eq_of_isConj d_conj_tGmat]; exact CFSG.Monster.Tri.orderOf_tGmat
  · rw [card_centralizer_of_isConj d_conj_tGmat]
    exact MonsterFiveGmat.natCard_centralizer_tGmat
  · have h := Id5A.hdx
    rw [Id5A.inv_x5a] at h
    exact mul_inv_eq_iff_eq_mul.2 h

/-- The element `c5_x5a` has order 5. -/
theorem orderOf_x5a : orderOf (gw Id5A.c5_x5a) = 5 :=
  orderOf_eq_prime Id5A.x5a_five Id5A.x5a_ne

/-- The element `c5_y11` has order 11. -/
theorem orderOf_y11 : orderOf (gw Id5A.c5_y11) = 11 :=
  orderOf_eq_prime Id5A.y11_eleven Id5A.y11_ne

/-- Order of `C(gz) ∩ C(w)` equals the stated value. -/
theorem Cw_card_eq : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
    Subgroup.centralizer ({gw wcW} : Set Gmat)) = Nat.card JS.Cs :=
  card_inf_centralizer_eq gz (gw wcW) hwz_wc

/-- `7` divides the order of `C(gz) ∩ C(w)`. -/
theorem h7_Cw : 7 ∣ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
    Subgroup.centralizer ({gw wcW} : Set Gmat)) := by
  rw [Cw_card_eq]
  refine JS.seven_dvd_card_Cs (JS_T2.hMA.trans rfl) (JS_T2.hMAi.trans rfl) (JS_T2.hMB.trans rfl)
    (JS_T2.hMBi.trans rfl) ?_
  show (wordElt aG bG OddData.W7) ^ 35 = 1
  apply Subtype.ext
  show ((wordElt aG bG OddData.W7 : HG) : Gmat) ^ 35 = 1
  rw [coe_wordElt]
  have e : prodG (wlist OddData.W7) = gw aW * gw biW * gw biW := by
    unfold OddData.W7 wlist
    simp only [List.map_cons, List.map_nil, prodG, List.prod_cons, List.prod_nil, mul_one, letW, mul_assoc]
  rw [e]
  exact Id35.pow35_ab2

/-- Lower bound `6048000 ≤ |C(gz) ∩ C(w)|`. -/
theorem hCwge_Cw : 6048000 ≤ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
    Subgroup.centralizer ({gw wcW} : Set Gmat)) := by
  haveI : Finite Gmat := finite_Gmat'
  rw [Cw_card_eq]
  exact JS.lb_Cs.trans (Subgroup.card_le_of_le JS.le_Cs)

/-- Lower bound `5^7 · 1209600 ≤ |C(gz)|`. -/
theorem hlow_C : 5 ^ 7 * 1209600 ≤ Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) := by
  haveI : Finite Gmat := finite_Gmat'
  have h := hlow_Q
  have h2 := Subgroup.card_le_card_group (Subgroup.closure ({aG, bG} : Set HG) ⊔ Qsub DG)
  have h3 : Nat.card HG = Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) := rfl
  omega

/-- Upper bound for `|C(gz) ∩ C(w)|` (assuming `Gmat = AutO`). -/
theorem Cw_le [Finite Gmat] (hG : Gmat = CFSG.Monster.Griess.AutO) :
    Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000 :=
  card_inf_le_Gmat' hG (gw wcW) gz wc_conj_xGmat hz5_gz gz_comm_wc h7_Cw

/-- The Monster-side order hypothesis `hO` in `Gmat`. -/
theorem hO_Gmat [Finite Gmat] : ∀ K : Subgroup Gmat,
    K ≤ Subgroup.centralizer ({gz} : Set Gmat) ⊓ Subgroup.centralizer ({gw wcW} : Set Gmat) →
    (∀ c ∈ Subgroup.centralizer ({gz} : Set Gmat) ⊓ Subgroup.centralizer ({gw wcW} : Set Gmat),
      ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
    Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({gz} : Set Gmat), k * g = g * k := by
  have hCs := JS_hCs (Cw_le CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth)
  refine hO_ambient gz (gw wcW) hwz_wc ?_
  intro K' h1 h2 h3 k hk g
  exact hO_of_JSetup JS hCs (JS_T2.hMA.trans rfl) (JS_T2.hMAi.trans rfl) (JS_T2.hMB.trans rfl)
    (JS_T2.hMBi.trans rfl) K' h1 h2 h3 k hk g

/-- **the Gmat instance of `C5BData`** -/
@[expose] noncomputable def instData : C5BData where
  z := gz
  w := gw wcW
  a := gw Id.c5_vp
  b := gw Id.c5_v2
  v := gw Id.c5_vp
  x5a := gw Id5A.c5_x5a
  y11 := gw Id5A.c5_y11
  hz5 := hz5_gz
  hwz := hwz_wc
  haz := mem_vp
  hbz := mem_v2
  hw := wc_sq
  hw1 := hw1_wc
  hwc := wc_conj_xGmat
  hab := Id.v1v2_comm
  hv := Id.isConj_vp_xGmat
  hx5a := orderOf_x5a
  hI := hI_x5a
  hy11 := orderOf_y11
  hcomm := Id5A.y11_x5a_comm.symm
  hVa := V4_vp
  hVb := V4_v2
  hVab := V4_ab
  h7 := h7_Cw
  hCwge := hCwge_Cw
  hlow := hlow_C
  hcover := by
    haveI : Finite Gmat := finite_Gmat'
    exact hcover_Gmat (Cw_le CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth)
  hO := by
    haveI : Finite Gmat := finite_Gmat'
    exact hO_Gmat
  hsq := by
    haveI : Finite Gmat := finite_Gmat'
    exact hsq_Gmat (Cw_le CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth)

/-- `|C(gz)| = 5^7 · 1209600` -/
theorem card_centralizer_gz :
    Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600 := by
  haveI : Finite Gmat := finite_Gmat'
  have hG : Gmat = CFSG.Monster.Griess.AutO := CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  exact card_centralizer_of_z co1FiveInputs hG gz (gw wcW) (gw Id.c5_vp) (gw Id.c5_v2)
    instData.hz5 instData.hwz instData.haz instData.hbz instData.hw instData.hw1 instData.hwc
    instData.hab instData.h7 instData.hCwge instData.hcover instData.hO instData.hVa instData.hVb
    instData.hVab instData.hlow

/-- `|C(gz) ⊓ C(gw wcW)| = 6048000` -/
theorem card_inf_gz_gw :
    Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000 := by
  haveI : Finite Gmat := finite_Gmat'
  exact le_antisymm (Cw_le CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth) hCwge_Cw

end CFSG.LeanEval.Ore.M.C5B.Gmat
