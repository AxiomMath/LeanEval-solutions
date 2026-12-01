module

public import LeanEval.Ore.Sporadic.HS.OrderNo14
public import LeanEval.Ore.Sporadic.B.P5A.Card5A
public import LeanEval.Ore.Sporadic.B.Five.T5

/-!
# `B` has no element of order `25` centralising `sFiveA`

`C_B(sFiveA)` has order `10·|HS|`, and contains `⟨sFiveA⟩ × E` with `E ≅ HS` of index `2`; an odd-order
element lies in this index-2 subgroup, whose `5`-part would force an element of order `25` in `HS`.
-/

public section

namespace CFSG.LeanEval.Ore.HS

theorem noOrder25_G0 : ∀ x : G0, orderOf x ≠ 25 := by
  intro x
  rcases cover_G0 x with rfl | ⟨k, hk⟩
  · simp
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    have h1 := MulEquiv.orderOf_eq (MulAut.conj c) (repG k.val)
    simp only [MulAut.conj_apply] at h1
    rw [← hc, h1]
    intro h25
    obtain ⟨n, hn, h1⟩ := repG_pow_eq_one k.val k.2
    have : 25 ∣ n := h25 ▸ orderOf_dvd_of_pow_eq_one h1
    simp only [ordCand, List.mem_cons, List.not_mem_nil, or_false] at hn
    omega

@[expose] def NoOrder25 (G : Type*) [Group G] : Prop := ∀ x : G, orderOf x ≠ 25

theorem NoOrder25.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (h : NoOrder25 H) :
    NoOrder25 G := by
  intro x
  rw [← MulEquiv.orderOf_eq e x]; exact h _

theorem noOrder25_HS : NoOrder25 CFSG.Blueprint.NativeSporadic.HS :=
  @NoOrder25.of_equiv CFSG.Blueprint.NativeSporadic.HS G0 _ _ nativeEquivG0 noOrder25_G0

end CFSG.LeanEval.Ore.HS

namespace CFSG.LeanEval.Ore.BD.P5B

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

theorem orderOf_eq_25_of_pow_five {G : Type*} [Group G] {e : G} (h25 : orderOf (e ^ 5) = 5) :
    orderOf e = 25 := by
  have hd : orderOf e ∣ 25 := by
    apply orderOf_dvd_of_pow_eq_one
    have h := pow_orderOf_eq_one (e ^ 5)
    rw [h25, ← pow_mul] at h
    exact h
  have hn : ¬ orderOf e ∣ 5 := by
    intro h
    have h5 : e ^ 5 = 1 := orderOf_dvd_iff_pow_eq_one.1 h
    rw [h5] at h25; simp at h25
  obtain ⟨i, hi, hio⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 (show orderOf e ∣ 5 ^ 2 by simpa using hd)
  interval_cases i
  · rw [hio] at hn; exact absurd (one_dvd _) hn
  · rw [hio] at hn; exact absurd (by norm_num) hn
  · rw [hio]; norm_num

theorem no25_centralizer_of_hs {Q : Type} [Group Q] [Finite Q] {t : Q}
    (ht5 : orderOf t = 5) {E : Subgroup Q} (hEC : E ≤ Subgroup.centralizer ({t} : Set Q))
    (eE : ↥E ≃* HS)
    (hC : Nat.card ↥(Subgroup.centralizer ({t} : Set Q)) = 443520000) :
    ∀ w ∈ Subgroup.centralizer ({t} : Set Q), orderOf w ≠ 25 := by
  have hcard : Nat.card ↥E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hZ : Subgroup.center ↥E = ⊥ := CFSG.LeanEval.Ore.P5A.center_eq_bot_of_hs_sub eE
  have ht : t ^ 5 = 1 := by
    have := pow_orderOf_eq_one t
    rwa [ht5] at this
  have hct : ∀ e ∈ E, Commute e t := fun e he => Subgroup.mem_centralizer_singleton_iff.1 (hEC he)
  set Z := Subgroup.zpowers t with hZdef
  have hcomm : ∀ (z : ↥Z) (e : ↥E), Commute (z : Q) (e : Q) := by
    rintro ⟨z, hz⟩ ⟨e, he⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    exact ((hct e he).zpow_right k).symm
  let φ : ↥Z × ↥E →* Q := MonoidHom.noncommCoprod Z.subtype E.subtype hcomm
  have hφ : ∀ z e, φ (z, e) = (z : Q) * e := fun z e =>
    MonoidHom.noncommCoprod_apply _ _ _ _
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨z, e⟩ hze
    rw [MonoidHom.mem_ker, hφ] at hze
    have hzE : (z : Q) ∈ E := by
      have : (z : Q) = ((e⁻¹ : ↥E) : Q) := eq_inv_of_mul_eq_one_left hze
      rw [this]; exact (e⁻¹).2
    have hc : (⟨z, hzE⟩ : ↥E) ∈ Subgroup.center ↥E := by
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
      show (g : Q) * z = z * g
      rw [← hk]
      exact ((hct g g.2).zpow_right k).eq
    rw [hZ, Subgroup.mem_bot] at hc
    have hz1 : (z : Q) = 1 := congrArg Subtype.val hc
    have hz1' : z = 1 := Subtype.ext hz1
    subst hz1'
    have : e = 1 := by simpa using hze
    subst this
    exact Subgroup.mem_bot.2 rfl
  set K := φ.range with hKdef
  have hKcard : Nat.card K = 5 * 44352000 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm, Nat.card_prod, hcard,
      hZdef, Nat.card_zpowers, ht5]
  have hKC : K ≤ Subgroup.centralizer ({t} : Set Q) := by
    rintro x ⟨⟨z, e⟩, rfl⟩
    rw [hφ]
    refine Subgroup.mul_mem _ ?_ (hEC e.2)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
    rw [Subgroup.mem_centralizer_singleton_iff, ← hk]
    exact (Commute.self_zpow t k).eq.symm
  set C := Subgroup.centralizer ({t} : Set Q)
  have hK'card : Nat.card (K.subgroupOf C) = 5 * 44352000 := by
    rw [← hKcard]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKC).toEquiv
  have hidx : (K.subgroupOf C).index = 2 := by
    have := Subgroup.card_mul_index (K.subgroupOf C)
    rw [hK'card, hC] at this
    omega
  haveI : (K.subgroupOf C).Normal := Subgroup.normal_of_index_eq_two hidx
  intro w hw hw25
  have hmem : (⟨w, hw⟩ : C) ^ 2 ∈ K.subgroupOf C := by
    have := Subgroup.pow_index_mem (K.subgroupOf C) (⟨w, hw⟩ : C)
    rwa [hidx] at this
  have hw2 : w ^ 2 ∈ K := (Subgroup.mem_subgroupOf.1 hmem)
  have hw26 : w = (w ^ 2) ^ 13 := by
    have : w ^ 25 = 1 := hw25 ▸ pow_orderOf_eq_one w
    calc w = w * (w ^ 25) := by rw [this, mul_one]
      _ = (w ^ 2) ^ 13 := by rw [← pow_mul, ← pow_succ']
  have hwK : w ∈ K := by rw [hw26]; exact Subgroup.pow_mem _ hw2 _
  obtain ⟨⟨z, e⟩, hze⟩ := hwK
  rw [hφ] at hze
  have hz5 : (z : Q) ^ 5 = 1 := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 z.2
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]
  have hw5 : w ^ 5 = ((e ^ 5 : ↥E) : Q) := by
    rw [← hze, (hcomm z e).mul_pow, hz5, one_mul]
    exact (Subgroup.coe_pow E e 5).symm
  have hwo5 : orderOf (w ^ 5) = 5 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hw25]; norm_num), hw25]
  have h1 : orderOf (((e ^ 5 : ↥E)) : Q) = orderOf (e ^ 5) := Subgroup.orderOf_coe _
  have h25 : orderOf (e ^ 5) = 5 := by
    rw [← h1, ← hw5]; exact hwo5
  have h2 : orderOf e = 25 := orderOf_eq_25_of_pow_five h25
  have h25E : ∀ x : ↥E, orderOf x ≠ 25 := @CFSG.LeanEval.Ore.HS.NoOrder25.of_equiv ↥E HS _ _ eE
    CFSG.LeanEval.Ore.HS.noOrder25_HS
  exact h25E e h2

theorem no25_centralizer_sFiveA' :
    ∀ w ∈ Subgroup.centralizer ({sFiveA} : Set CFSG.Blueprint.NativeSporadic.B), orderOf w ≠ 25 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨E, hEC, ⟨eE⟩⟩ := tabBFiveAHS_of_cert
  exact no25_centralizer_of_hs orderOf_sFiveA hEC eE CFSG.LeanEval.Ore.P5A.card_centralizer_sFiveA

end CFSG.LeanEval.Ore.BD.P5B
