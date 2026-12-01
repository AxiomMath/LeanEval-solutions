module

public import LeanEval.Ore.Sporadic.B.C23.BSide
public import LeanEval.Ore.Sporadic.B.Primes.Invol

/-!
# B, 23: the 2-part of `|C_B(z)|` for `z` of order 23 is at most `2`
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.B23

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem comm_of_mem_cent {G : Type*} [Group G] {g k : G}
    (h : g ∈ Subgroup.centralizer ({k} : Set G)) : g * k = k * g := by
  rw [Subgroup.mem_centralizer_singleton_iff] at h
  exact h

theorem mem_cent_of_comm {G : Type*} [Group G] {g k : G} (h : g * k = k * g) :
    g ∈ Subgroup.centralizer ({k} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h

theorem conj_comm {G : Type*} [Group G] (c a b : G) (h : a * b = b * a) :
    (c * a * c⁻¹) * (c * b * c⁻¹) = (c * b * c⁻¹) * (c * a * c⁻¹) := by
  calc (c * a * c⁻¹) * (c * b * c⁻¹) = c * (a * b) * c⁻¹ := by group
    _ = c * (b * a) * c⁻¹ := by rw [h]
    _ = _ := by group

theorem exists_central_invol {G : Type*} [Group G] [Finite G] (Q : Subgroup G)
    (hQ : Nat.card Q = 4) : ∃ t ∈ Q, orderOf t = 2 ∧ ∀ q ∈ Q, q * t = t * q := by
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hP : IsPGroup 2 Q := IsPGroup.of_card (n := 2) (by rw [hQ]; norm_num)
  haveI : Nontrivial (Subgroup.center Q) := hP.center_nontrivial
  have hc4 : Nat.card (Subgroup.center Q) ∣ 4 := hQ ▸ Subgroup.card_subgroup_dvd_card _
  have hc1 : Nat.card (Subgroup.center Q) ≠ 1 := by
    intro h; exact (Subgroup.center Q).nontrivial_iff_ne_bot.1 inferInstance
      (Subgroup.eq_bot_of_card_eq _ h)
  have h2c : 2 ∣ Nat.card (Subgroup.center Q) := by
    have : Nat.card (Subgroup.center Q) ∈ Nat.divisors 4 := by simp [hc4]
    have hd : Nat.divisors 4 = {1, 2, 4} := by decide
    rw [hd] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h hc1
    · rw [h]
    · rw [h]; norm_num
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) 2 h2c
  refine ⟨(((x : Subgroup.center Q) : Q) : G), ((x : Subgroup.center Q) : Q).2, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hx
  · intro q hq
    have := Subgroup.mem_center_iff.1 x.2 ⟨q, hq⟩
    exact congrArg Subtype.val this

theorem k_eq_one (k : Fin 4) (h : 23 ∣ babyCentOrder k) : k = 1 := by
  fin_cases k
  · norm_num [babyCentOrder] at h
  · rfl
  · norm_num [babyCentOrder] at h
  · norm_num [babyCentOrder] at h

theorem baby_one_of_dvd {t z : CFSG.Blueprint.NativeSporadic.B} (ht2 : orderOf t = 2) (hz : orderOf z = 23) (htz : z * t = t * z) :
    BabyInv 1 t := by
  obtain ⟨k, hk⟩ := CFSG.Monster.Existence.babyTableIII.1 t ht2
  have hzc : z ∈ Subgroup.centralizer ({t} : Set CFSG.Blueprint.NativeSporadic.B) :=
    mem_cent_of_comm htz
  have hd := Subgroup.orderOf_dvd_natCard _ hzc
  rw [hz, hk.2] at hd
  have := k_eq_one k hd
  subst this
  exact hk

theorem orderOf_conj_eq {G : Type*} [Group G] (c z : G) : orderOf (c * z * c⁻¹) = orderOf z :=
  orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective z

theorem card_map_conj {G : Type*} [Group G] (c : G) (Q : Subgroup G) :
    Nat.card (Q.map (MulAut.conj c).toMonoidHom) = Nat.card Q :=
  Subgroup.card_map_of_injective (MulAut.conj c).injective

theorem mem_map_conj {G : Type*} [Group G] (c : G) (Q : Subgroup G) {q' : G}
    (h : q' ∈ Q.map (MulAut.conj c).toMonoidHom) : ∃ q ∈ Q, q' = c * q * c⁻¹ := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, hq, rfl⟩

theorem conj_to_xB {t : CFSG.Blueprint.NativeSporadic.B} (hk : BabyInv 1 t) :
    ∃ c : CFSG.Blueprint.NativeSporadic.B, c * t * c⁻¹ = xB := by
  haveI : Finite CFSG.Blueprint.NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have h := CFSG.Monster.Existence.babyTableIII.2 1 t xB hk babyInv_one_xB
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact ⟨c, hc⟩

theorem pow_four_of_card {G : Type*} [Group G] [Finite G] (Q : Subgroup G) (hQ : Nat.card Q = 4)
    {q : G} (hq : q ∈ Q) : q ^ 4 = 1 := by
  have h4 : (⟨q, hq⟩ : Q) ^ 4 = 1 := by rw [← hQ]; exact pow_card_eq_one'
  exact congrArg Subtype.val h4

theorem two_group_abs {G : Type*} [Group G] [Finite G] (z x : G) (hz : orderOf z = 23)
    (hconj : ∀ t : G, orderOf t = 2 → z * t = t * z → ∃ c : G, c * t * c⁻¹ = x)
    (hle : ∀ y : G, orderOf y = 23 → y ∈ Subgroup.centralizer ({x} : Set G) →
      ∀ Q : Subgroup G, Q ≤ Subgroup.centralizer ({x} : Set G) →
        Q ≤ Subgroup.centralizer ({y} : Set G) → (∀ q ∈ Q, q ^ 4 = 1) → Nat.card Q ≤ 2)
    (Q : Subgroup G) (hQz : Q ≤ Subgroup.centralizer ({z} : Set G)) (hQ : Nat.card Q = 4) :
    False := by
  obtain ⟨t, htQ, ht2, htc⟩ := exists_central_invol Q hQ
  have htz' : t * z = z * t := comm_of_mem_cent (hQz htQ)
  obtain ⟨c, hc⟩ := hconj t ht2 htz'.symm
  have hz'o : orderOf (c * z * c⁻¹) = 23 := by rw [orderOf_conj_eq]; exact hz
  have hz'x : c * z * c⁻¹ ∈ Subgroup.centralizer ({x} : Set G) := by
    rw [← hc]
    exact mem_cent_of_comm (conj_comm c z t htz'.symm)
  have h2 := hle _ hz'o hz'x (Q.map (MulAut.conj c).toMonoidHom) ?_ ?_ ?_
  · rw [card_map_conj, hQ] at h2; omega
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_map_conj c Q hq'
    rw [← hc]
    exact mem_cent_of_comm (conj_comm c q t (htc q hq))
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_map_conj c Q hq'
    exact mem_cent_of_comm (conj_comm c q z (comm_of_mem_cent (hQz hq)))
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_map_conj c Q hq'
    rw [conj_pow, pow_four_of_card Q hQ hq]; group

theorem card_two_group_lt (z : CFSG.Blueprint.NativeSporadic.B) (hz : orderOf z = 23)
    (Q : Subgroup CFSG.Blueprint.NativeSporadic.B)
    (hQz : Q ≤ Subgroup.centralizer ({z} : Set CFSG.Blueprint.NativeSporadic.B))
    (hQ : Nat.card Q = 4) : False := by
  haveI : Finite CFSG.Blueprint.NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  refine two_group_abs z xB hz ?_ ?_ Q hQz hQ
  · intro t ht2 htz
    exact conj_to_xB (baby_one_of_dvd ht2 hz htz)
  · intro y hy hyx Q hQx hQy hQ4
    exact card_two_group_le_two hy hyx Q hQx hQy hQ4

theorem B23_two_part (z : CFSG.Blueprint.NativeSporadic.B) (hz : orderOf z = 23) :
    ¬ 4 ∣ Nat.card (Subgroup.centralizer ({z} : Set CFSG.Blueprint.NativeSporadic.B)) := by
  intro h4
  haveI : Finite CFSG.Blueprint.NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥(Subgroup.centralizer ({z} : Set CFSG.Blueprint.NativeSporadic.B)))
    2 (n := 2) (by norm_num; exact h4)
  refine card_two_group_lt z hz (H.map (Subgroup.centralizer ({z} : Set CFSG.Blueprint.NativeSporadic.B)).subtype) ?_ ?_
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hH]; norm_num

end CFSG.LeanEval.Ore.B23
