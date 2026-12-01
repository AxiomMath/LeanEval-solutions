module

public import LeanEval.Ore.Sporadic.BP.CapB

/-!
# B: the 2-part of `|C_B(z)|` for `z` of order 19 is below `2^4`
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BP

open Subgroup CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem exists_central_invol_pow {G : Type*} [Group G] [Finite G] (Q : Subgroup G) (k : ℕ)
    (hk : 0 < k) (hQ : Nat.card Q = 2 ^ k) : ∃ t ∈ Q, orderOf t = 2 ∧ ∀ q ∈ Q, q * t = t * q := by
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [hQ]; exact Nat.one_lt_two_pow hk.ne')
  have hP : IsPGroup 2 Q := IsPGroup.of_card (n := k) hQ
  haveI : Nontrivial (Subgroup.center Q) := hP.center_nontrivial
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : 2 ∣ Nat.card (Subgroup.center Q) := by
    have hpc : IsPGroup 2 (Subgroup.center Q) := hP.to_subgroup _
    obtain ⟨n, hn⟩ := hpc.exists_card_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      have : Nat.card (Subgroup.center Q) = 1 := by simpa using hn
      exact absurd (Subgroup.eq_bot_of_card_eq _ this)
        ((Subgroup.center Q).nontrivial_iff_ne_bot.1 inferInstance)
    rw [hn]; exact dvd_pow_self 2 hn0
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Q) 2 hcard
  refine ⟨(((x : Subgroup.center Q) : Q) : G), ((x : Subgroup.center Q) : Q).2, ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hx
  · intro q hq
    have := Subgroup.mem_center_iff.1 x.2 ⟨q, hq⟩
    exact congrArg Subtype.val this

theorem k_eq_zero_of_dvd_19 (k : Fin 4) (h : 19 ∣ babyCentOrder k) : k = 0 := by
  fin_cases k
  · rfl
  · norm_num [babyCentOrder] at h
  · norm_num [babyCentOrder] at h
  · norm_num [babyCentOrder] at h

/-- Abstract form: if every involution commuting with `z` (order `19`) has
`|C(t) ∩ C(z)| ≤ 76`, then `16 ∤ |C(z)|`. -/
theorem no_sixteen_abs {G : Type*} [Group G] [Finite G] (z : G) (hz : orderOf z = 19)
    (hcap : ∀ t : G, orderOf t = 2 → t * z = z * t →
      Nat.card (centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G) : Subgroup G) ≤ 76) :
    ¬ 2 ^ 4 ∣ Nat.card (centralizer ({z} : Set G)) := by
  intro h
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := centralizer ({z} : Set G)) 2 h
  set Q : Subgroup G := K.map (centralizer ({z} : Set G)).subtype with hQdef
  have hQcard : Nat.card Q = 2 ^ 4 := by
    rw [hQdef, Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
  have hQz : ∀ q ∈ Q, q * z = z * q := by
    intro q hq
    obtain ⟨c, -, rfl⟩ := hq
    exact Subgroup.mem_centralizer_singleton_iff.1 c.2
  obtain ⟨t, htQ, ht2, htc⟩ := exists_central_invol_pow Q 4 (by norm_num) hQcard
  have htz : t * z = z * t := hQz t htQ
  have hcap' := hcap t ht2 htz
  set H : Subgroup G := centralizer ({t} : Set G) ⊓ centralizer ({z} : Set G) with hH
  have hQH : Q ≤ H := by
    intro q hq
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    · exact htc q hq
    · exact hQz q hq
  have h16 : 2 ^ 4 ∣ Nat.card H := hQcard ▸ Subgroup.card_dvd_of_le hQH
  have hzH : z ∈ H := ⟨Subgroup.mem_centralizer_singleton_iff.2 htz.symm,
    Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have h19 : 19 ∣ Nat.card H := by
    have := Subgroup.orderOf_dvd_natCard H hzH
    rwa [hz] at this
  have h304 : 2 ^ 4 * 19 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h16 h19
  have hpos : 0 < Nat.card H := Nat.card_pos
  have := Nat.le_of_dvd hpos h304
  omega

/-- The 2-part of `|C_B(z)|` is below `2^4` for `z` of order 19. -/
theorem B19_tight_two (z : B) (hz : orderOf z = 19) :
    ¬ 2 ^ 4 ∣ Nat.card (centralizer ({z} : Set B)) := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  refine no_sixteen_abs z hz ?_
  intro t ht2 htz
  obtain ⟨k, hk⟩ := CFSG.Monster.Existence.babyTableIII.1 t ht2
  have hzc : z ∈ Subgroup.centralizer ({t} : Set B) := by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact htz.symm
  have hd := Subgroup.orderOf_dvd_natCard _ hzc
  rw [hz, hk.2] at hd
  have hk0 := k_eq_zero_of_dvd_19 k hd
  subst hk0
  exact capB_19 hk hz htz

end CFSG.LeanEval.Ore.BP
