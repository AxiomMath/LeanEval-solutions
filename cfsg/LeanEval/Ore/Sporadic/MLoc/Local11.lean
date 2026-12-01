module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.M12
public import LeanEval.Ore.Sporadic.Local.Absorb
public import LeanEval.Ore.Sporadic.MLoc.NormCent
public import CFSG.HardMathSupport.Dickson.BMRows.M11Holds

/-!
# M-11A: `LocalStmt t11 11`

`C(x11) = ⟨x11⟩ × m12K` (corpus: `m12L_eq_centralizer_of_bound`, `card_centralizer_x11_holds`), and
`m12K ≅ M12` satisfies Ore.  An element `n` of `C_M(M12)` with `n x11 n⁻¹ = x11 ^ 3`
(the order-5 element of `11:5 ⊂ L2(11)`) feeds the central-product absorption `L1`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.HardMathSupport.Dickson.BMRows.M11 CFSG.Blueprint
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.AGLEmbedding.Norton.Gen11
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal
  CFSG.AGLEmbedding.Norton.MON11_13
  CFSG.Blueprint.NativeSporadic

attribute [local instance] commutatorElement

/-- an element of `Gmat` conjugating `x11` to `x11 ^ 4` (a word in the corpus elements gen11W2/W3) -/
theorem exists_n0 : ∃ n0 : Gmat, n0 * t11 * n0⁻¹ = t11 ^ 4 := by
  obtain ⟨hx, hy, hxy, hx1, h3, h4, -, -⟩ := eleven_gw_facts
  have hy3 := eleven_data_facts.1
  have hrot := CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.eleven_rot_fact
    Certificates.certificate41508
  have hc : Commute (gw gen11W0) (gw gen11W1) := hxy
  have key := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.conj_word_eps
    (x₃ := gw gen11W2) (x₄ := gw gen11W3) hx hy hxy
    (by rw [h3, mul_inv_cancel_right, ((hc.pow_pow 6 3).symm).eq])
    (by rw [hy3, mul_inv_cancel_right]) (by rw [h4, mul_inv_cancel_right])
    (by rw [hrot, mul_inv_cancel_right]) [true, false, true, true, false] (1, 0)
  refine ⟨CFSG.HardMathSupport.Timmesfeld.SporadicBalance.wordG (gw gen11W2) (gw gen11W3)
    [true, false, true, true, false], ?_⟩
  have e : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.wordActN
      [true, false, true, true, false] (1, 0) = (4, 0) := by decide
  rw [e] at key
  simpa [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.eps, t11] using key

/-- `n0 ^ j` conjugates `t11` to `t11 ^ (4 ^ j)` -/
theorem conj_pow_t11 {n0 : Gmat} (h : n0 * t11 * n0⁻¹ = t11 ^ 4) (j : ℕ) :
    n0 ^ j * t11 * (n0 ^ j)⁻¹ = t11 ^ (4 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : n0 ^ (j + 1) * t11 * (n0 ^ (j + 1))⁻¹ = n0 * (n0 ^ j * t11 * (n0 ^ j)⁻¹) * n0⁻¹ := by
      rw [pow_succ']; group
    rw [e, ih, ← conj_pow, h, ← pow_mul, pow_succ']

theorem not_dvd_pred_pow (e : ℕ) : ¬ 11 ∣ 4 ^ (2 ^ e) - 1 := by
  intro hd
  have hpos : 1 ≤ 4 ^ (2 ^ e) := Nat.one_le_pow _ _ (by norm_num)
  have h1 : (1 : ℕ) ≡ 4 ^ (2 ^ e) [MOD 11] := (Nat.modEq_iff_dvd' hpos).2 hd
  have h2 : ((4 : ZMod 11)) ^ (2 ^ e) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1.symm
    simpa using this
  have h3 : orderOf (4 : ZMod 11) = 5 :=
    orderOf_eq_prime (by decide) (by decide)
  have h4 : 5 ∣ 2 ^ e := h3 ▸ orderOf_dvd_of_pow_eq_one h2
  have h5 : 5 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h4
  omega

theorem m12K_perfect : ⁅m12K, m12K⁆ = m12K := by
  haveI := isSimpleGroup_m12K
  have hc : commutator m12K = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator m12K) with h | h
    · exfalso
      obtain ⟨a, b, hab⟩ := m12K_noncomm
      have h1 : ⁅a, b⁆ = 1 := by
        rw [← Subgroup.mem_bot, ← h]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact hab (commutatorElement_eq_one_iff_mul_comm.1 h1)
    · exact h
  have h := Subgroup.map_commutator (⊤ : Subgroup m12K) ⊤ m12K.subtype
  have hm : (⊤ : Subgroup m12K).map m12K.subtype = m12K := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [hm] at h
  have hc' : ⁅(⊤ : Subgroup m12K), ⊤⁆ = ⊤ := hc
  rw [hc', hm] at h
  exact h.symm

theorem commutator_cent_eq :
    ⁅Subgroup.centralizer ({t11} : Set Gmat), Subgroup.centralizer ({t11} : Set Gmat)⁆ = m12K := by
  apply le_antisymm
  · rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ m12L := by rw [m12L_eq_centralizer_of_bound centElevenBound_holds]; exact ha
    have hb' : b ∈ m12L := by rw [m12L_eq_centralizer_of_bound centElevenBound_holds]; exact hb
    obtain ⟨⟨k1, y1⟩, rfl⟩ := ha'
    obtain ⟨⟨k2, y2⟩, rfl⟩ := hb'
    rw [m12LHom_apply, m12LHom_apply]
    have c1 : (k1 : Gmat) * y1 = y1 * k1 := (commute_m12K_zpowers k1 y1).eq
    have c2 : (k2 : Gmat) * y2 = y2 * k2 := (commute_m12K_zpowers k2 y2).eq
    rw [c1, c2, commutatorElement_mul_mul_of_commute (y1 : Gmat) y2 k1 k2
      (commute_m12K_zpowers k1 y1).eq.symm (commute_m12K_zpowers k2 y1).eq.symm
      (commute_m12K_zpowers k1 y2).eq.symm (commute_m12K_zpowers k2 y2).eq.symm]
    have hy : ⁅(y1 : Gmat), (y2 : Gmat)⁆ = 1 := by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 y1.2
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 y2.2
      rw [← hi, ← hj, commutatorElement_eq_one_iff_mul_comm]
      exact ((Commute.zpow_zpow_self _ i j)).eq
    rw [hy, one_mul]
    have hh := Subgroup.commutator_mem_commutator k1.2 k2.2
    rwa [m12K_perfect] at hh
  · conv_lhs => rw [← m12K_perfect]
    exact Subgroup.commutator_mono (m12K_le_centralizer) (m12K_le_centralizer)

theorem m12K_ore : ∀ k ∈ m12K, ∃ a ∈ m12K, ∃ b ∈ m12K, ⁅a, b⁆ = k := by
  obtain ⟨e⟩ := nonempty_m12K_mulEquiv_native
  haveI : IsSimpleGroup m12K := isSimpleGroup_m12K
  haveI : Finite m12K := Nat.finite_of_card_ne_zero (by rw [card_m12K]; norm_num)
  haveI : Finite (Carrier .M12) := Finite.of_equiv _ e.toEquiv
  haveI : IsSimpleGroup (Carrier .M12) := e.symm.isSimpleGroup
  have hnc : ¬ IsMulCommutative (Carrier .M12) := by
    intro h
    have := isSimpleGroup_m12K
    obtain ⟨a, b, hab⟩ := m12K_noncomm
    apply hab
    apply e.injective
    rw [map_mul, map_mul]
    exact h.is_comm.comm _ _
  have hU := ore_sporadic_M12 hnc
  have hU' : commutatorSet m12K = Set.univ := commutatorSet_eq_univ_of_mulEquiv e hU
  intro k hk
  have : (⟨k, hk⟩ : m12K) ∈ commutatorSet m12K := hU' ▸ Set.mem_univ _
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 this
  exact ⟨a, a.2, b, b.2, congrArg Subtype.val hab⟩

theorem K_stable {n : Gmat}
    (hL : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat),
      n * g * n⁻¹ ∈ Subgroup.centralizer ({t11} : Set Gmat)) :
    ∀ k ∈ m12K, n * k * n⁻¹ ∈ m12K := by
  intro k hk
  rw [← commutator_cent_eq] at hk ⊢
  have hmap : (⁅Subgroup.centralizer ({t11} : Set Gmat), Subgroup.centralizer ({t11} : Set Gmat)⁆).map
      (MulAut.conj n).toMonoidHom ≤
      ⁅Subgroup.centralizer ({t11} : Set Gmat), Subgroup.centralizer ({t11} : Set Gmat)⁆ := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    have hh : (MulAut.conj n).toMonoidHom ⁅a, b⁆ =
        ⁅(MulAut.conj n).toMonoidHom a, (MulAut.conj n).toMonoidHom b⁆ :=
      map_commutatorElement _ a b
    rw [hh]
    exact Subgroup.commutator_mem_commutator (hL a ha) (hL b hb)
  exact hmap (Subgroup.mem_map.2 ⟨k, hk, rfl⟩)

theorem exists_n11 : ∃ n : Gmat, ∃ m : ℕ, Nat.Coprime m 11 ∧ (∀ k ∈ m12K, n * k = k * n) ∧
    n * t11 * n⁻¹ = t11 ^ (m + 1) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨n0, h0⟩ := exists_n0
  have hpos : 0 < orderOf n0 := orderOf_pos n0
  obtain ⟨e, r, hr, ho⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  set n1 := n0 ^ (2 ^ e) with hn1
  have hord : orderOf n1 = r := by
    rw [hn1, orderOf_pow_of_dvd (pow_ne_zero _ (by norm_num)) ⟨r, ho⟩, ho]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hpos1 : 0 < orderOf n1 := orderOf_pos n1
  have h1 : n1 * t11 * n1⁻¹ = t11 ^ (4 ^ (2 ^ e)) := conj_pow_t11 h0 _
  set μ := 4 ^ (2 ^ e) with hμ
  have hμpos : 1 ≤ μ := Nat.one_le_pow _ _ (by norm_num)
  have ht1 : t11 ^ μ ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [show orderOf t11 = 11 from orderOf_x11] at this
    have h4 : 11 ∣ 4 := Nat.Prime.dvd_of_dvd_pow (by norm_num) this
    omega
  -- n1 normalises the centraliser of t11
  have hL : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat),
      n1 * g * n1⁻¹ ∈ Subgroup.centralizer ({t11} : Set Gmat) := by
    intro g hg
    rw [← (centralizer_pow_eq_of_prime (y := t11) orderOf_x11 ht1 : Subgroup.centralizer ({t11 ^ μ} : Set Gmat) = Subgroup.centralizer ({t11} : Set Gmat)), Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hg' := Subgroup.mem_centralizer_iff.1 hg t11 rfl
    rw [← h1]
    calc n1 * t11 * n1⁻¹ * (n1 * g * n1⁻¹) = n1 * (t11 * g) * n1⁻¹ := by group
      _ = n1 * (g * t11) * n1⁻¹ := by rw [hg']
      _ = _ := by group
  have hK : ∀ k, k ∈ m12K ↔ n1 * k * n1⁻¹ ∈ m12K := by
    refine mem_iff_conj_mem m12K n1 hpos1 (K_stable hL)
  haveI := isSimpleGroup_m12K
  haveI : Finite m12K := Nat.finite_of_card_ne_zero (by rw [card_m12K]; norm_num)
  have hOut : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer m12K) ≤ 2 := by
    obtain ⟨e12⟩ := nonempty_m12K_mulEquiv
    exact CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds m12K inferInstance
      m12K_noncomm .M12 ⟨e12⟩
  obtain ⟨k0, hk0, hk0e⟩ := exists_inner_conj m12K n1 hK (by rw [hord]; exact hr) hOut
  have hk0t : t11 * k0 = k0 * t11 := Subgroup.mem_centralizer_iff.1 (m12K_le_centralizer hk0) t11 rfl
  refine ⟨k0⁻¹ * n1, μ - 1, ?_, ?_, ?_⟩
  · exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 (not_dvd_pred_pow e)).symm
  · intro k hk
    calc k0⁻¹ * n1 * k = k0⁻¹ * (n1 * k * n1⁻¹) * n1 := by group
      _ = k0⁻¹ * (k0 * k * k0⁻¹) * n1 := by rw [hk0e k hk]
      _ = k * (k0⁻¹ * n1) := by group
  · rw [Nat.sub_add_cancel hμpos]
    calc k0⁻¹ * n1 * t11 * (k0⁻¹ * n1)⁻¹ = k0⁻¹ * (n1 * t11 * n1⁻¹) * k0 := by group
      _ = k0⁻¹ * t11 ^ μ * k0 := by rw [h1]
      _ = t11 ^ μ := by
        rw [mul_assoc, (Commute.pow_left (show Commute t11 k0 from hk0t) μ).eq]
        group

theorem M_local_11_proof : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat), g ∈ commutatorSet Gmat := by
  intro g hg
  obtain ⟨n, m, hm, hn, hnt⟩ := exists_n11
  have hgL : g ∈ m12L := by
    rw [m12L_eq_centralizer_of_bound (centElevenBound_holds)]; exact hg
  obtain ⟨⟨k, y⟩, rfl⟩ := hgL
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).2 y.2
  have hj' : t11 ^ j = (y : Gmat) := hj
  have hcomm : ∀ k ∈ m12K, t11 * k = k * t11 := fun k hk =>
    Subgroup.mem_centralizer_iff.1 (m12K_le_centralizer hk) t11 rfl
  have h := pow_mul_mem_commutatorSet m12K t11 n 11 m (by norm_num)
    orderOf_x11 hnt hm hcomm hn m12K_ore j k k.2
  rw [m12LHom_apply, ← hj']
  have hc : (k : Gmat) * t11 ^ j = t11 ^ j * k := ((Commute.pow_left (hcomm k k.2) j)).eq.symm
  rw [hc]
  exact h

end CFSG.LeanEval.Ore.M
