module

public import LeanEval.Ore.Sporadic.B5B.Link
public import LeanEval.Ore.Sporadic.B.Five.T5
public import LeanEval.Ore.Sporadic.BD.P5B.No25Input

/-!
# Baby Monster: an order-`25` element of `C_B(zFive)` has no commuting involution

Reduction to the Monster.  An involution `t` of `B` commuting with `w` of order `25` and `w⁵ = zFive^c`
lifts (through `π5 : C_M(tGmat) → B`, kernel `⟨tGmat⟩`) to `Gmat` data: `W` of order `25` with
`W⁵ = gz^j` (`FiveLift`), an element `T ≠ 1, s` (`T² ∈ {1, s}`) and the involution `s` (a conjugate of
`tGmat`), all commuting with `W`.  This contradicts `|C_M(25A)| = 250`, whose `2`-part is `2`
(`gmat_no_two_commuting_with_25`, the only remaining input: a finite computation in `C(gz) = 5^{1+6}:2.J2`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.P5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Blueprint CFSG.Monster.B CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.LeanEval.Ore.M.C5B.B5B
open CFSG.Monster.B.Pinned (zFive)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
/-- **Monster input.**  An element `W` of order `25` of the Monster-type group `Gmat` with
`W⁵ ∈ ⟨gz⟩ ∖ 1` (`gz` a `5B` element) has `2`-part of `|C(W)|` equal to `2` (`|C_M(25A)| = 250`): there is
no pair `T ≠ 1, s` with `s` an involution, `T² ∈ {1, s}`, `T` commuting with `s`, both commuting with `W`
(without `Commute T s` this is FALSE: `C(25A)` contains 5 involutions)
(this would give a Klein four group or a cyclic group of order `4` in `C(W)`). -/
theorem gmat_no_two_commuting_with_25 (W T s : Gmat) (j : ℕ) (hj : ¬ 5 ∣ j)
    (hW : orderOf W = 25) (hW5 : W ^ 5 = gz ^ j) (hT : Commute T W) (hs : Commute s W)
    (hTsc : Commute T s) (hs2 : orderOf s = 2) (hT1 : T ≠ 1) (hTs : T ≠ s) (hT2 : T ^ 2 = 1 ∨ T ^ 2 = s) : False := by
  haveI : Finite Gmat := finite_Gmat'
  -- `gz` is a power of `W`
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).2 hj).symm (by norm_num : 1 < 5)
  have hgz : gz = W ^ (5 * m) := by
    have h1 := pow_mod_orderOf gz (j * m)
    rw [hz5_gz, hm, pow_one] at h1
    rw [h1, pow_mul, ← hW5, pow_mul]
  have hcz : ∀ g : Gmat, Commute g W → gz * g = g * gz := fun g hg => by
    rw [hgz]; exact (hg.symm.pow_left (5 * m)).eq
  -- lift to `H = C(gz)`
  obtain ⟨Wh, hWh⟩ : ∃ x : HG, (x : Gmat) = W := ⟨⟨W, mem_HG (hcz W (Commute.refl W))⟩, rfl⟩
  obtain ⟨Th, hTh⟩ : ∃ x : HG, (x : Gmat) = T := ⟨⟨T, mem_HG (hcz T hT)⟩, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ x : HG, (x : Gmat) = s := ⟨⟨s, mem_HG (hcz s hs)⟩, rfl⟩
  have hs2' : s ^ 2 = 1 := by rw [← hs2]; exact pow_orderOf_eq_one s
  have hGle : Nat.card HG ≤ 5 ^ 7 * 1209600 := le_of_eq card_centralizer_gz
  haveI hQn : (Qfull DG).Normal := JS.normal_Qfull hGle
  have hQp : IsPGroup 5 (Qfull DG) := isPGroup_Qfull DG
  have hQexp : ∀ q ∈ Qfull DG, q ^ 5 = 1 := pow_five_of_mem_Qfull DG (fun i => by
    rw [DG.hq5 i]; fin_cases i <;> simp [DG, sL])
  have hzj : DG.z ^ j ∈ Qfull DG :=
    (Qfull DG).pow_mem (Qsub_le_Qfull DG (Subgroup.subset_closure (Or.inr rfl))) _
  have hWh5 : Wh ^ 5 = DG.z ^ j := Subtype.ext (by rw [Subgroup.coe_pow, hWh]; exact hW5)
  -- a 2-element of `Q` is trivial
  have hQ2 : ∀ g : HG, g ∈ Qfull DG → g ^ 4 = 1 → g = 1 := by
    intro g hg h4
    obtain ⟨k, hk⟩ := hQp ⟨g, hg⟩
    have hk' : g ^ (5 ^ k) = 1 := by simpa using congrArg Subtype.val hk
    have h1 : orderOf g ∣ Nat.gcd (5 ^ k) 4 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk') (orderOf_dvd_of_pow_eq_one h4)
    rw [Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 5 4)] at h1
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h1)
  have hWQ : Wh ∉ Qfull DG := by
    intro hq
    have h1 := hQexp _ hq
    rw [hWh5] at h1
    have := orderOf_dvd_of_pow_eq_one h1
    rw [DG.orderOf_z] at this
    exact hj this
  have hsne : sh ≠ 1 := by
    intro h
    have : s = 1 := by rw [← hsh, h]; rfl
    rw [this, orderOf_one] at hs2; omega
  have hsq : sh ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, hsh]; exact hs2')
  have hTq : Th ^ 2 = 1 ∨ Th ^ 2 = sh := by
    rcases hT2 with h | h
    · left; exact Subtype.ext (by rw [Subgroup.coe_pow, hTh]; exact h)
    · right; exact Subtype.ext (by rw [Subgroup.coe_pow, hTh, hsh]; exact h)
  have hxω : sh * Wh = Wh * sh := Subtype.ext (by simpa [hsh, hWh] using hs.eq)
  have hyω : Th * Wh = Wh * Th := Subtype.ext (by simpa [hTh, hWh] using hT.eq)
  have hxy : sh * Th = Th * sh := Subtype.ext (by simpa [hsh, hTh] using hTsc.symm.eq)
  have hT1' : Th ≠ 1 := fun h => hT1 (by rw [← hTh, h]; rfl)
  have hTs' : Th ≠ sh := fun h => hTs (by rw [← hTh, ← hsh, h])
  have hω5 : Wh ^ 5 ∈ Qfull DG := by rw [hWh5]; exact hzj
  have key := gamma_no_V4_avoiding_neg Wh sh Th hω5 hWQ hxω hyω hxy hsq hTq hsne hT1' hTs'
  -- an involution `a` commuting with `Wh` and congruent to `w` modulo `Q`
  have hww : JS.w ^ 2 = 1 := JS_wsq
  obtain ⟨a, haw, ha2, haW⟩ : ∃ a : HG, a * JS.w⁻¹ ∈ Qfull DG ∧ a ^ 2 = 1 ∧ a * Wh = Wh * a := by
    rcases key with h | h | h
    · exact ⟨sh, h, hsq, hxω⟩
    · have hy2 : Th ^ 2 ∈ Qfull DG := sq_mem_of_mul_inv_mem (Qfull DG) h hww
      rcases hTq with h2 | h2
      · exact ⟨Th, h, h2, hyω⟩
      · rw [h2] at hy2
        exact absurd (hQ2 sh hy2 (by rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, one_pow])) hsne
    · have hxy2 : (sh * Th) ^ 2 ∈ Qfull DG := sq_mem_of_mul_inv_mem (Qfull DG) h hww
      rw [(Commute.mul_pow (show Commute sh Th from hxy) 2), hsq, one_mul] at hxy2
      rcases hTq with h2 | h2
      · refine ⟨sh * Th, h, ?_, ?_⟩
        · rw [Commute.mul_pow (show Commute sh Th from hxy), hsq, h2, one_mul]
        · rw [mul_assoc, hyω, ← mul_assoc, hxω, mul_assoc]
      · rw [h2] at hxy2
        exact absurd (hQ2 sh hxy2 (by rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, one_pow])) hsne
  -- `a` is `Q`-conjugate to `w`
  have hodd : Odd (orderOf (a * JS.w⁻¹)) := by
    obtain ⟨k, hk⟩ := hQp ⟨a * JS.w⁻¹, haw⟩
    have hk' : (a * JS.w⁻¹) ^ (5 ^ k) = 1 := by simpa using congrArg Subtype.val hk
    exact Odd.of_dvd_nat (Odd.pow (by decide : Odd 5)) (orderOf_dvd_of_pow_eq_one hk')
  obtain ⟨s0, hs0, hs0a⟩ := exists_conj_of_sq_eq_one ha2 hww hodd
  have hs0Q : s0 ∈ Qfull DG := (Subgroup.zpowers_le.2 haw) hs0
  -- `c = s0⁻¹ Wh s0` commutes with `w`
  set c : HG := s0⁻¹ * Wh * s0 with hc
  have hcw : c * JS.w = JS.w * c := by
    have h := haW
    rw [hs0a] at h
    calc c * JS.w = s0⁻¹ * (Wh * (s0 * JS.w * s0⁻¹)) * s0 := by rw [hc]; group
      _ = s0⁻¹ * ((s0 * JS.w * s0⁻¹) * Wh) * s0 := by rw [← h]
      _ = JS.w * c := by rw [hc]; group
  have hc5 : c ^ 5 = DG.z ^ j := by
    have e : c = s0⁻¹ * Wh * (s0⁻¹)⁻¹ := by rw [hc, inv_inv]
    rw [e, conj_pow, hWh5, inv_inv]
    have hzc : DG.z ^ j * s0 = s0 * DG.z ^ j :=
      (Commute.pow_left (show Commute DG.z s0 from DG.hzc s0 |>.symm) j).eq
    rw [mul_assoc, hzc]; group
  have := Cs_pow_five_eq_one c hcw (by rw [hc5]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  rw [hc5] at this
  have h5 := orderOf_dvd_of_pow_eq_one this
  rw [DG.orderOf_z] at h5
  exact hj h5

theorem ker_cases {x : ↥(cent tGmat)} (hx : x ∈ π5.ker) : x = 1 ∨ x = tC := by
  rw [π5_ker] at hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have h2 : tC ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact tC_sq
  have e : tC ^ n = tC ^ (n % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rw [e]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

/-- core: `w⁵ = zFive^c`. -/
theorem core25 (w t : NativeSporadic.B) (c : ℕ) (hc : ¬ 5 ∣ c) (hw : orderOf w = 25)
    (hwc : w ^ 5 = zFive ^ c) (ht : orderOf t = 2) (hcm : Commute t w) : False := by
  haveI : Finite Gmat := CFSG.LeanEval.Ore.M.C5B.finite_Gmat'
  obtain ⟨u0, hu0⟩ := π5_surj w
  obtain ⟨t0, ht0⟩ := π5_surj t
  -- the lift `ŵ = u0 ^ 2` has order 25
  have d1 : 25 ∣ orderOf u0 := by
    have := orderOf_map_dvd π5 u0
    rwa [hu0, hw] at this
  have d2 : orderOf u0 ∣ 50 := by
    have hk : u0 ^ 25 ∈ π5.ker := by
      rw [MonoidHom.mem_ker, map_pow, hu0, ← hw, pow_orderOf_eq_one]
    have := sq_eq_one_of_mem_ker hk
    apply orderOf_dvd_of_pow_eq_one
    rw [show 50 = 25 * 2 by norm_num, pow_mul]; exact this
  have ho : orderOf u0 = 25 ∨ orderOf u0 = 50 := by
    obtain ⟨k, hk⟩ := d1
    have hk2 : orderOf u0 ≤ 50 := Nat.le_of_dvd (by norm_num) d2
    have hpos : 0 < orderOf u0 := orderOf_pos _
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · left; omega
    · right; omega
  set wh : ↥(cent tGmat) := u0 ^ 2 with hwh
  have hwho : orderOf wh = 25 := by
    rw [hwh, orderOf_pow' _ (by norm_num)]
    rcases ho with h | h <;> rw [h] <;> norm_num
  have hπw : π5 wh = w ^ 2 := by rw [hwh, map_pow, hu0]
  -- the order-5 element `ũ = ŵ ^ 5`
  set ut : ↥(cent tGmat) := wh ^ 5 with hut
  have huto : orderOf ut = 5 := by
    rw [hut, orderOf_pow' _ (by norm_num), hwho]
    decide
  have hπu : π5 ut ∈ Subgroup.zpowers zFive := by
    rw [hut, map_pow, hπw, ← pow_mul, show 2 * 5 = 5 * 2 by norm_num, pow_mul, hwc, ← pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨m, j, hj, hmu⟩ := fiveLift_holds (ut : Gmat) ut.2
    (by rw [Subgroup.orderOf_coe]; exact huto) hπu
  -- `t0` commutes with `ŵ`
  set a : ↥(cent tGmat) := t0 * wh * t0⁻¹ * wh⁻¹ with ha
  have hak : a ∈ π5.ker := by
    rw [MonoidHom.mem_ker, ha]
    simp only [map_mul, map_inv, hπw, ht0]
    have hc2 : t * (w * w) = (w * w) * t := (hcm.mul_right hcm).eq
    rw [pow_two, hc2]; group
  have hacomm : Commute a wh := mem_ker_commute hak
  have ha2 := sq_eq_one_of_mem_ker hak
  have ha1 : a = 1 := by
    have e : t0 * wh * t0⁻¹ = a * wh := by rw [ha]; group
    have h25 : (t0 * wh * t0⁻¹) ^ 25 = 1 := by
      have : t0 * wh * t0⁻¹ = (MulAut.conj t0) wh := by simp [MulAut.conj_apply]
      rw [this, ← map_pow, ← hwho, pow_orderOf_eq_one, map_one]
    have hw25 : wh ^ 25 = 1 := by
      have := pow_orderOf_eq_one wh
      rwa [hwho] at this
    rw [e, hacomm.mul_pow, hw25, mul_one,
      show 25 = 2 * 12 + 1 by norm_num, pow_succ, pow_mul, ha2, one_pow, one_mul] at h25
    exact h25
  have hcommt : t0 * wh = wh * t0 := by
    have e : t0 * wh * t0⁻¹ = a * wh := by rw [ha]; group
    rw [ha1, one_mul, mul_inv_eq_iff_eq_mul] at e
    exact e
  -- facts about `t0`
  have ht1 : t0 ≠ 1 := by
    intro h
    rw [h, map_one] at ht0
    rw [← ht0, orderOf_one] at ht
    omega
  have ht2 : t0 ^ 2 ∈ π5.ker := by
    have ht2' : t ^ 2 = 1 := by
      have := pow_orderOf_eq_one t
      rwa [ht] at this
    rw [MonoidHom.mem_ker, map_pow, ht0, ht2']
  have ht0ne : t0 ≠ tC := by
    intro h
    have hk : π5 tC = 1 := by
      have : tC ∈ π5.ker := by rw [π5_ker]; exact Subgroup.mem_zpowers _
      exact this
    rw [h, hk] at ht0
    rw [← ht0, orderOf_one] at ht
    omega
  -- transport to `Gmat`
  have conjO : ∀ x : Gmat, orderOf (m * x * m⁻¹) = orderOf x := fun x => by
    have := MulEquiv.orderOf_eq (MulAut.conj m) x
    simpa [MulAut.conj_apply] using this
  have hcommG : (t0 : Gmat) * (wh : Gmat) = (wh : Gmat) * (t0 : Gmat) := by
    have := congrArg Subtype.val hcommt
    simpa using this
  have htG : tGmat * (wh : Gmat) = (wh : Gmat) * tGmat := by
    have := Subgroup.mem_centralizer_singleton_iff.1 wh.2
    exact this.symm
  refine gmat_no_two_commuting_with_25 (m * (wh : Gmat) * m⁻¹) (m * (t0 : Gmat) * m⁻¹)
    (m * tGmat * m⁻¹) j hj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [conjO, Subgroup.orderOf_coe, hwho]
  · rw [conj_pow]
    have : (wh : Gmat) ^ 5 = (ut : Gmat) := rfl
    rw [this, hmu]
  · show m * (t0 : Gmat) * m⁻¹ * (m * (wh : Gmat) * m⁻¹) = m * (wh : Gmat) * m⁻¹ * (m * (t0 : Gmat) * m⁻¹)
    calc _ = m * ((t0 : Gmat) * (wh : Gmat)) * m⁻¹ := by group
      _ = m * ((wh : Gmat) * (t0 : Gmat)) * m⁻¹ := by rw [hcommG]
      _ = _ := by group
  · show m * tGmat * m⁻¹ * (m * (wh : Gmat) * m⁻¹) = m * (wh : Gmat) * m⁻¹ * (m * tGmat * m⁻¹)
    calc _ = m * (tGmat * (wh : Gmat)) * m⁻¹ := by group
      _ = m * ((wh : Gmat) * tGmat) * m⁻¹ := by rw [htG]
      _ = _ := by group
  · have htt : (t0 : Gmat) * tGmat = tGmat * (t0 : Gmat) :=
      Subgroup.mem_centralizer_singleton_iff.1 t0.2
    show m * (t0 : Gmat) * m⁻¹ * (m * tGmat * m⁻¹) = m * tGmat * m⁻¹ * (m * (t0 : Gmat) * m⁻¹)
    calc _ = m * ((t0 : Gmat) * tGmat) * m⁻¹ := by group
      _ = m * (tGmat * (t0 : Gmat)) * m⁻¹ := by rw [htt]
      _ = _ := by group
  · rw [conjO]; exact orderOf_tGmat
  · intro h
    apply ht1
    apply Subtype.ext
    have h1 : (t0 : Gmat) = m⁻¹ * (m * (t0 : Gmat) * m⁻¹) * m := by group
    rw [h1, h]; simp
  · intro h
    apply ht0ne
    apply Subtype.ext
    have h1 : (t0 : Gmat) = m⁻¹ * (m * (t0 : Gmat) * m⁻¹) * m := by group
    rw [h1, h]; show _ = tGmat; group
  · rcases ker_cases ht2 with h | h
    · left
      have : (t0 : Gmat) ^ 2 = 1 := by
        have := congrArg Subtype.val h; simpa using this
      rw [conj_pow, this]; simp
    · right
      have : (t0 : Gmat) ^ 2 = tGmat := by
        have := congrArg Subtype.val h; simpa [tC] using this
      rw [conj_pow, this]

/-- Without the hypothesis `w⁵ = zFive^c`: use the classification `hT_5` of the order-`5` elements; the
`5A`-case is excluded by `h5A` (`no25_centralizer_sFiveA`). -/
theorem no_involution_centralizes_25_zFive'
    (h5A : ∀ w ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B), orderOf w ≠ 25)
    (w : NativeSporadic.B) (hw : w ∈ Subgroup.centralizer ({zFive} : Set NativeSporadic.B))
    (hw25 : orderOf w = 25) (t : NativeSporadic.B) (ht : orderOf t = 2)
    (hc : Commute t w) : False := by
  have hu5 : orderOf (w ^ 5) = 5 := by
    rw [orderOf_pow' _ (by norm_num), hw25]; norm_num
  obtain ⟨t5, ⟨c, hc5, h | h⟩, hconj⟩ := CFSG.LeanEval.Ore.BFive.hT_5 _ hu5
  all_goals
    obtain ⟨g, hg⟩ := isConj_iff.1 hconj
    have hwg : orderOf (g⁻¹ * w * g) = 25 := by
      have := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) w
      simpa [MulAut.conj_apply] using this.trans hw25
    have hwg5 : (g⁻¹ * w * g) ^ 5 = t5 := by
      have : (g⁻¹ * w * g) ^ 5 = g⁻¹ * w ^ 5 * g := by
        have := conj_pow (a := g⁻¹) (b := w) (i := 5)
        simpa using this
      rw [this, ← hg]; group
  · subst h
    refine core25 (g⁻¹ * w * g) (g⁻¹ * t * g) c hc5 hwg hwg5 ?_ ?_
    · have := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) t
      simpa [MulAut.conj_apply] using this.trans ht
    · show g⁻¹ * t * g * (g⁻¹ * w * g) = g⁻¹ * w * g * (g⁻¹ * t * g)
      calc _ = g⁻¹ * (t * w) * g := by group
        _ = g⁻¹ * (w * t) * g := by rw [hc.eq]
        _ = _ := by group
  · subst h
    have h5 : sFiveA ^ 5 = 1 := by
      rw [← orderOf_sFiveA]; exact pow_orderOf_eq_one _
    have hmem : (g⁻¹ * w * g) ∈ Subgroup.centralizer ({sFiveA ^ c} : Set NativeSporadic.B) :=
      Subgroup.mem_centralizer_iff.2 fun h hh => by
        rw [Set.mem_singleton_iff.1 hh, ← hwg5]
        exact ((Commute.refl _).pow_right 5).eq.symm
    rw [centralizer_pow_eq_of_coprime_five h5
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hc5).symm] at hmem
    exact h5A _ hmem hwg

end CFSG.LeanEval.Ore.BD.P5B
