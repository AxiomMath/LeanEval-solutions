module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Cover
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD4
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Id0
public import LeanEval.Ore.Sporadic.MLoc.C5B.Inst
public import LeanEval.Ore.Sporadic.MLoc.C5B.H2C

/-!
# C5B-J: `hcover` in `Gmat`, modulo the isolation facts

`JS : JSetup DG` (G = C(z)); the elements `w = gw wcW`, `v' = gw c5_vp`, `v'' = gw c5_vpp` are words in
`aG, bG` (`wordElt`), so `T2` applies.  `hcover_Gmat`: the isolation facts `5⁴ ∣ |C(z) ⊓ C(v')|`,
`5⁴ ∣ |C(z) ⊓ C(v'')|` and `|C(z) ⊓ C(w)| ≤ 6048000` give `hcover`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M.C5B

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

theorem c5w_eq : Id.c5_w = wcW := rfl

theorem wc_sq : gw wcW * gw wcW = 1 := by
  have h := Id.hcj
  rw [c5w_eq] at h
  have e : gw wcW = (gw Id.c5_cj)⁻¹ * gw Id.xW * gw Id.c5_cj := by
    rw [← h]; group
  rw [e]
  calc (gw Id.c5_cj)⁻¹ * gw Id.xW * gw Id.c5_cj * ((gw Id.c5_cj)⁻¹ * gw Id.xW * gw Id.c5_cj)
      = (gw Id.c5_cj)⁻¹ * (gw Id.xW * gw Id.xW) * gw Id.c5_cj := by group
    _ = 1 := by
      rw [Id.gw_xW, ← pow_two, ← orderOf_xGmat, pow_orderOf_eq_one]; group

theorem gz_comm_wc : gz * gw wcW = gw wcW * gz := by
  rw [gw_wc]; exact gz_comm_word _

/-- `w` in `C(z)` -/
@[expose] noncomputable def wG : HG := ⟨gw wcW, mem_HG gz_comm_wc⟩

theorem wG_eq : wG = wordElt aG bG T2.Ww := Subtype.ext (by
  rw [coe_wordElt]; exact gw_wc)

theorem c5vp_eq : Id.c5_vp = xvpW := rfl

theorem prodG_vp : prodG (wlist [3, 0, 3, 0, 3, 0, 3, 0]) = gw Id.c5_vp := (gw_xvp).symm

theorem prodG_vpp : prodG (wlist [3, 3, 1, 3, 3, 1, 3, 3, 1]) = gw Id.c5_vpp := (gw_vpp).symm

theorem vp_mem : gz * gw Id.c5_vp = gw Id.c5_vp * gz := by
  rw [← prodG_vp]; exact gz_comm_word _

theorem vpp_mem : gz * gw Id.c5_vpp = gw Id.c5_vpp * gz := by
  rw [← prodG_vpp]; exact gz_comm_word _

@[expose] noncomputable def xvpE : HG := ⟨gw Id.c5_vp, mem_HG vp_mem⟩
@[expose] noncomputable def xvppE : HG := ⟨gw Id.c5_vpp, mem_HG vpp_mem⟩

theorem xvpE_eq : xvpE = wordElt aG bG [3, 0, 3, 0, 3, 0, 3, 0] :=
  Subtype.ext (by rw [coe_wordElt, prodG_vp]; rfl)

theorem xvppE_eq : xvppE = wordElt aG bG [3, 3, 1, 3, 3, 1, 3, 3, 1] :=
  Subtype.ext (by rw [coe_wordElt, prodG_vpp]; rfl)

/-- the `JSetup` for `G = C(z)` -/
@[expose] noncomputable def JS : JSetup DG where
  a := aG
  b := bG
  w := wG
  MA := Inst.MA
  MAi := Inst.MAi
  MB := Inst.MB
  MBi := Inst.MBi
  lvls := Inst.chainData
  hω := hω_G
  ha := Act_a
  hb := Act_b
  hai := Inst.MAi_ok
  hbi := Inst.MBi_ok
  hc := Inst.chain_ok
  hprod := Inst.chain_prod
  haw := Subtype.ext (by
    have h := wc_comm_word [0]
    simp only [wlist, List.map_cons, List.map_nil, prodG_cons, prodG_nil, mul_one, letW] at h
    exact h.symm)
  hbw := Subtype.ext (by
    have h := wc_comm_word [2]
    simp only [wlist, List.map_cons, List.map_nil, prodG_cons, prodG_nil, mul_one, letW] at h
    exact h.symm)

theorem JS_T2 : T2Hyp JS :=
  ⟨by show Inst.MA = T2.MA0; decide +kernel, by show Inst.MAi = T2.MAi0; decide +kernel,
    by show Inst.MB = T2.MB0; decide +kernel, by show Inst.MBi = T2.MBi0; decide +kernel⟩

theorem wm_vp : T2.wm [3, 0, 3, 0, 3, 0, 3, 0] = T2.wm T2.Wvp := by decide +kernel

theorem wm_vpp : T2.wm [3, 3, 1, 3, 3, 1, 3, 3, 1] = T2.wm T2.Wvpp := by decide +kernel

theorem JS_aw : Act DG JS.w (T2.wm T2.Ww) := by
  have h := JS_T2.act_word T2.Ww
  change Act DG (wordElt aG bG T2.Ww) _ at h
  rw [← wG_eq] at h
  exact h

theorem JS_avp : Act DG xvpE (T2.wm T2.Wvp) := by
  have h := JS_T2.act_word [3, 0, 3, 0, 3, 0, 3, 0]
  change Act DG (wordElt aG bG [3, 0, 3, 0, 3, 0, 3, 0]) _ at h
  rw [← xvpE_eq, wm_vp] at h
  exact h

theorem JS_avpp : Act DG xvppE (T2.wm T2.Wvpp) := by
  have h := JS_T2.act_word [3, 3, 1, 3, 3, 1, 3, 3, 1]
  change Act DG (wordElt aG bG [3, 3, 1, 3, 3, 1, 3, 3, 1]) _ at h
  rw [← xvppE_eq, wm_vpp] at h
  exact h

theorem hwz_wc : gw wcW ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
  Subgroup.mem_centralizer_singleton_iff.2 gz_comm_wc.symm

theorem JS_w_mem : JS.w ∈ JS.Cs := Subgroup.mem_centralizer_singleton_iff.2 rfl

theorem JS_wsq : JS.w ^ 2 = 1 :=
  Subtype.ext (by
    show (gw wcW) ^ 2 = 1
    rw [pow_two]; exact wc_sq)

theorem xvpE_mem : xvpE ∈ JS.Cs :=
  Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
    show gw Id.c5_vp * gw wcW = gw wcW * gw Id.c5_vp
    rw [← prodG_vp]; exact (wc_comm_word _).symm))

theorem xvppE_mem : xvppE ∈ JS.Cs :=
  Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
    show gw Id.c5_vpp * gw wcW = gw wcW * gw Id.c5_vpp
    rw [← prodG_vpp]; exact (wc_comm_word _).symm))

theorem xvpE_sq : xvpE ^ 2 = 1 := Subtype.ext (by
  show gw Id.c5_vp ^ 2 = 1
  exact Id.vp_sq)

theorem xvppE_sq : xvppE ^ 2 = 1 := Subtype.ext (by
  show gw Id.c5_vpp ^ 2 = 1
  exact Id.vpp_sq)

theorem JS_hCs (hCs : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000) : Nat.card JS.Cs ≤ 6048000 := by
  have := card_inf_centralizer_eq gz (gw wcW) hwz_wc
  rw [this] at hCs
  exact hCs

/-- **`hcover`** for `C(z) ⊓ C(w)` in `Gmat`, `w = gw wcW`: given the order bound on `C(z) ⊓ C(w)`. -/
theorem hcover_Gmat
    (hCs : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000) :
    ∀ t ∈ Subgroup.centralizer ({gz} : Set Gmat) ⊓ Subgroup.centralizer ({gw wcW} : Set Gmat),
      t * t = 1 → t ≠ 1 → t ≠ gw wcW →
      5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
        Subgroup.centralizer ({t} : Set Gmat)) := by
  refine hcover_ambient gz (gw wcW) hwz_wc ?_
  have hCs' : Nat.card JS.Cs ≤ 6048000 := by
    have := card_inf_centralizer_eq gz (gw wcW) hwz_wc
    rw [this] at hCs
    exact hCs
  have hvp : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xvpE} : Set HG)) := by
    have := card_inf_centralizer_eq gz (gw Id.c5_vp) (Subgroup.mem_centralizer_singleton_iff.2 vp_mem.symm)
    have h4 := iso_vp
    rw [this] at h4
    exact h4
  have hvpp : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xvppE} : Set HG)) := by
    have := card_inf_centralizer_eq gz (gw Id.c5_vpp) (Subgroup.mem_centralizer_singleton_iff.2 vpp_mem.symm)
    have h6 := iso_vpp
    rw [this] at h6
    exact (pow_dvd_pow 5 (by norm_num)).trans h6
  refine JS.hcover_G JS_T2 hCs' JS_aw ?_ ?_ ?_ JS_avp JS_avpp ?_ ?_ hvp hvpp
  · exact Subtype.ext (by
      show (gw wcW) ^ 2 = 1
      rw [pow_two]; exact wc_sq)
  · exact Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
      show gw Id.c5_vp * gw wcW = gw wcW * gw Id.c5_vp
      rw [← prodG_vp]; exact (wc_comm_word _).symm))
  · exact Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
      show gw Id.c5_vpp * gw wcW = gw wcW * gw Id.c5_vpp
      rw [← prodG_vpp]; exact (wc_comm_word _).symm))
  · exact Subtype.ext (by
      show gw Id.c5_vp ^ 2 = 1
      exact Id.vp_sq)
  · exact Subtype.ext (by
      show gw Id.c5_vpp ^ 2 = 1
      exact Id.vpp_sq)

theorem wc_conj_xGmat : IsConj (gw wcW) xGmat := by
  have h := Id.hcj
  rw [c5w_eq, Id.gw_xW] at h
  exact isConj_iff.2 ⟨gw Id.c5_cj, h⟩

/-- **2A-involutions of `C(z)`** (those conjugate to `tGmat`) are `C(z)`-conjugate to `v''`.  Needs
`|C(z)| = 5^7·1209600`, `|C(z) ⊓ C(w)| = 6048000`, and `v' ~ xGmat`. -/
theorem twoA_invol_conj_vpp [Finite Gmat]
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hvp : IsConj (gw Id.c5_vp) xGmat) :
    ∀ t ∈ Subgroup.centralizer ({gz} : Set Gmat), orderOf t = 2 → IsConj t tGmat →
      ∃ c ∈ Subgroup.centralizer ({gz} : Set Gmat), c * t * c⁻¹ = gw Id.c5_vpp := by
  intro t ht ho hct
  set Cw := Subgroup.centralizer ({gz} : Set Gmat) ⊓ Subgroup.centralizer ({gw wcW} : Set Gmat) with hCwdef
  let H : Subgroup HG := Cw.subgroupOf HG
  have hHcard : Nat.card H = Nat.card Cw :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : Cw ≤ HG)).toEquiv
  have hcardz' : Nat.card HG = 5 ^ 7 * 1209600 := hcardz
  have h2 : (Nat.card HG).factorization 2 = (Nat.card H).factorization 2 := by
    rw [hHcard, hCw, hcardz', two_part_C_z, two_part_C_w]
  let fS : HG := ⟨t, ht⟩
  have hfS : orderOf fS = 2 := by rw [← Subgroup.orderOf_coe]; exact ho
  have hp : IsPGroup 2 (Subgroup.zpowers fS) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hfS]; norm_num
  obtain ⟨s, hs⟩ := exists_conj_into_of_two_part H h2 fS hp
  -- `t1 = s⁻¹ t s` lies in `C(z) ⊓ C(w)`, as an element of `G = C(z)`
  set t1 : HG := s⁻¹ * fS * s with ht1def
  have ht1Cw : (t1 : Gmat) ∈ Cw := hs
  have ht1o : orderOf t1 = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj s⁻¹) fS
    have e : (MulAut.conj s⁻¹) fS = t1 := by
      simp only [MulAut.conj_apply, ht1def, inv_inv]
    rw [e, hfS] at this; exact this
  have ht1sq : t1 ^ 2 = 1 := by rw [← ht1o]; exact pow_orderOf_eq_one t1
  have ht1mem : t1 ∈ JS.Cs :=
    Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
      exact Subgroup.mem_centralizer_singleton_iff.1 ht1Cw.2))
  obtain ⟨c, hc, hcases⟩ := JS.invol_class JS_T2 (JS_hCs hCw.le) ht1mem ht1sq JS_w_mem xvpE_mem
    xvppE_mem JS_aw JS_avp JS_avpp JS_wsq xvpE_sq xvppE_sq
  have key : ∀ x : HG, c * t1 * c⁻¹ = x → ∃ d ∈ Subgroup.centralizer ({gz} : Set Gmat), d * t * d⁻¹ = (x : Gmat) := by
    intro x hx
    refine ⟨((c * s⁻¹ : HG) : Gmat), (c * s⁻¹ : HG).2, ?_⟩
    have e : (c * s⁻¹) * fS * (c * s⁻¹)⁻¹ = x := by rw [← hx, ht1def]; group
    have := congrArg (fun y : HG => (y : Gmat)) e
    simpa [fS] using this
  have hxt : ¬ IsConj (gw wcW) tGmat := fun h =>
    CFSG.Monster.Existence.not_isConj_xGmat_tGmat (wc_conj_xGmat.symm.trans h)
  have hxt' : ¬ IsConj (gw Id.c5_vp) tGmat := fun h =>
    CFSG.Monster.Existence.not_isConj_xGmat_tGmat (hvp.symm.trans h)
  rcases hcases with h | h | h | h
  · exfalso
    have : t1 = 1 := by
      have h2 : c⁻¹ * (c * t1 * c⁻¹) * c = t1 := by group
      rw [← h2, h]; group
    rw [this, orderOf_one] at ht1o
    exact absurd ht1o (by norm_num)
  · exfalso
    obtain ⟨d, -, hd⟩ := key _ h
    exact hxt ((isConj_iff.2 ⟨d, hd⟩).symm.trans hct)
  · exfalso
    obtain ⟨d, -, hd⟩ := key _ h
    exact hxt' ((isConj_iff.2 ⟨d, hd⟩).symm.trans hct)
  · exact key _ h

theorem JS_w_val : ((JS.w : HG) : Gmat) = gw wcW := rfl

theorem xvpE_val : ((xvpE : HG) : Gmat) = gw Id.c5_vp := rfl

/-- **`hsq`** in the exact form of `h5B2C_of_structure`: squares of order-4 elements of `C(z) ⊓ C(w)` are
conjugate to `w` or `v'`. -/
theorem hsq_Gmat
    (hCs : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000) :
    ∀ f ∈ Subgroup.centralizer ({gz} : Set Gmat) ⊓ Subgroup.centralizer ({gw wcW} : Set Gmat),
      orderOf f = 4 → IsConj (gw wcW) (f ^ 2) ∨ IsConj (gw Id.c5_vp) (f ^ 2) := by
  intro f hf ho
  let f' : HG := ⟨f, hf.1⟩
  have hf'o : orderOf f' = 4 := by rw [← Subgroup.orderOf_coe]; exact ho
  have hf'mem : f' ∈ JS.Cs :=
    Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (by
      exact Subgroup.mem_centralizer_singleton_iff.1 hf.2))
  obtain ⟨c, hc, h⟩ := JS.sq_class JS_T2 (JS_hCs hCs) hf'mem hf'o JS_w_mem xvpE_mem JS_aw JS_avp
    JS_wsq xvpE_sq
  have key : ∀ x : HG, c * f' ^ 2 * c⁻¹ = x → IsConj (x : Gmat) (f ^ 2) := by
    intro x hx
    refine isConj_iff.2 ⟨((c⁻¹ : HG) : Gmat), ?_⟩
    have e : c⁻¹ * x * c⁻¹⁻¹ = f' ^ 2 := by rw [← hx]; group
    have := congrArg (fun y : HG => (y : Gmat)) e
    simpa [f'] using this
  rcases h with h | h
  · left
    have h1 := key JS.w h
    rwa [JS_w_val] at h1
  · right
    have h1 := key xvpE h
    rwa [xvpE_val] at h1

end CFSG.LeanEval.Ore.M.C5B.Gmat
