module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Group

/-!
# Generic Sylow facts for the `p = 11` piece of J4-P

Let `Q ≤ G` be a Sylow `p`-subgroup of order `p ^ 3` and exponent `p`.  Then every `p`-element has
`g ^ p = 1`, and the centraliser of every element of order `p` has order divisible by `p ^ 2`.
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem exists_conj_sylow (Q : Subgroup G) (hQ : Nat.card Q = p ^ (Nat.card G).factorization p)
    {S : Subgroup G} (hS : IsPGroup p S) : ∃ c : G, ∀ s ∈ S, c * s * c⁻¹ ∈ Q := by
  let SQ : Sylow p G := Sylow.ofCard Q hQ
  obtain ⟨R, hR⟩ := hS.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G R SQ
  refine ⟨c, fun s hs => ?_⟩
  have h1 : s ∈ (R : Subgroup G) := hR hs
  have h2 : MulAut.conj c s ∈ MulAut.conj c • (R : Subgroup G) :=
    Subgroup.smul_mem_pointwise_smul _ _ _ h1
  rw [← Sylow.coe_subgroup_smul, hc] at h2
  have e : (SQ : Subgroup G) = Q := rfl
  rw [e] at h2
  simpa [MulAut.conj_apply] using h2

theorem no_order_sq (Q : Subgroup G) (hQ : Nat.card Q = p ^ (Nat.card G).factorization p)
    (hexp : ∀ x ∈ Q, x ^ p = 1) (g : G) : orderOf g ≠ p ^ 2 := by
  intro hg
  have hS : IsPGroup p (zpowers g) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hg])
  obtain ⟨c, hc⟩ := exists_conj_sylow Q hQ hS
  have h1 := hexp _ (hc g (mem_zpowers g))
  have h2 : (c * g * c⁻¹) ^ p = c * g ^ p * c⁻¹ := conj_pow
  rw [h2] at h1
  have h3 : g ^ p = 1 := by
    calc g ^ p = c⁻¹ * (c * g ^ p * c⁻¹) * c := by group
      _ = 1 := by rw [h1]; group
  have := orderOf_dvd_of_pow_eq_one h3
  rw [hg] at this
  have hpp := hp.out.two_le
  have : p ^ 2 ≤ p := Nat.le_of_dvd hp.out.pos this
  nlinarith

theorem sq_dvd_card_cent_aux {P : Subgroup G} (hP : Nat.card P = p ^ 3) {t : G} (htP : t ∈ P)
    (ht : orderOf t = p) : p ^ 2 ∣ Nat.card (centralizer ({t} : Set G)) := by
  set K : Subgroup G := centralizer ({t} : Set G) ⊓ P with hK
  have hKP : K ≤ P := inf_le_right
  have hKdvd : Nat.card K ∣ p ^ 3 := hP ▸ Subgroup.card_dvd_of_le hKP
  obtain ⟨k, hk, hkK⟩ := (Nat.dvd_prime_pow hp.out).1 hKdvd
  have htK : t ∈ K := ⟨mem_centralizer_singleton_iff.2 rfl, htP⟩
  have hzt : zpowers t ≤ K := (zpowers_le).2 htK
  have hcardz : Nat.card (zpowers t) = p := by rw [Nat.card_zpowers, ht]
  have hpK : p ∣ Nat.card K := by
    have := Subgroup.card_dvd_of_le hzt
    rwa [hcardz] at this
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by
      rcases Nat.lt_or_ge k 1 with h0 | h1
      · have : k = 0 := by omega
        rw [this, pow_zero] at hkK
        rw [hkK] at hpK
        exact (hp.out.one_lt.ne' (Nat.dvd_one.1 hpK)).elim
      · omega
    have hKz : zpowers t = K := by
      apply Subgroup.eq_of_le_of_card_ge hzt
      rw [hkK, hk1, hcardz]; simp
    -- the centre of `P` is nontrivial
    have ht1 : t ≠ 1 := by
      intro h1; rw [h1, orderOf_one] at ht; exact hp.out.one_lt.ne' ht.symm
    haveI : Nontrivial P := ⟨⟨⟨t, htP⟩, 1, fun h => ht1 (congrArg Subtype.val h)⟩⟩
    have hPp : IsPGroup p P := IsPGroup.of_card (n := 3) hP
    haveI := hPp.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center P)
    have hzc : ∀ y : P, y * (z : P) = (z : P) * y := fun y => Subgroup.mem_center_iff.1 z.2 y
    have hz1 : ((z : P) : G) ≠ 1 := by
      intro h1
      apply hz
      exact Subtype.ext (Subtype.ext (by simpa using h1))
    have hzK : ((z : P) : G) ∈ K := by
      refine ⟨mem_centralizer_singleton_iff.2 ?_, (z : P).2⟩
      have := congrArg Subtype.val (hzc ⟨t, htP⟩)
      simpa using this.symm
    rw [← hKz] at hzK
    have hord : orderOf ((z : P) : G) = p := by
      have hd : orderOf ((z : P) : G) ∣ p := ht ▸ orderOf_dvd_of_mem_zpowers hzK
      rcases (Nat.dvd_prime hp.out).1 hd with h1 | h1
      · exact absurd (orderOf_eq_one_iff.1 h1) hz1
      · exact h1
    have hz' : zpowers ((z : P) : G) = zpowers t := by
      apply Subgroup.eq_of_le_of_card_ge ((zpowers_le).2 hzK)
      rw [hcardz, Nat.card_zpowers, hord]
    have htz : t ∈ zpowers ((z : P) : G) := hz' ▸ mem_zpowers t
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 htz
    have hcentral : ∀ y ∈ P, y * t = t * y := by
      intro y hy
      have := congrArg Subtype.val (hzc ⟨y, hy⟩)
      have hc : Commute ((z : P) : G) y := by simpa [Commute, SemiconjBy] using this.symm
      rw [← hj]
      exact ((hc.symm.zpow_right j)).eq
    have hPK : P ≤ K := fun y hy => ⟨mem_centralizer_singleton_iff.2 (hcentral y hy), hy⟩
    have hKeq : K = P := le_antisymm hKP hPK
    rw [hKeq, hP, hk1] at hkK
    have hpp := hp.out.two_le
    have : p ^ 3 = p ^ 1 := hkK
    have : p ^ 3 > p ^ 1 := Nat.pow_lt_pow_right hpp (by norm_num)
    omega
  have : p ^ 2 ∣ Nat.card K := by rw [hkK]; exact pow_dvd_pow p hk2
  exact this.trans (Subgroup.card_dvd_of_le inf_le_left)

theorem sq_dvd_card_cent (Q : Subgroup G) (hQ : Nat.card Q = p ^ (Nat.card G).factorization p)
    (hQ3 : Nat.card Q = p ^ 3) {t : G} (ht : orderOf t = p) :
    p ^ 2 ∣ Nat.card (centralizer ({t} : Set G)) := by
  have hS : IsPGroup p (zpowers t) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht]; simp)
  obtain ⟨c, hc⟩ := exists_conj_sylow Q hQ hS
  have htQ : c * t * c⁻¹ ∈ Q := hc t (mem_zpowers t)
  refine sq_dvd_card_cent_aux (P := Q.map (MulAut.conj c⁻¹).toMonoidHom) ?_ ?_ ht
  · rw [Subgroup.card_map_of_injective (MulAut.conj c⁻¹).injective, hQ3]
  · exact ⟨_, htQ, by simp [MulAut.conj_apply]; group⟩

end CFSG.LeanEval.Ore.J4P
