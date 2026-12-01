module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Normal `p`-subgroups of groups with small `p`-part

For `p ^ 3 ∤ |G|` and commuting elements `z, y` of order `p` with `y ∉ ⟨z⟩`, `⟨z⟩ ⊔ ⟨y⟩` is a
Sylow `p`-subgroup (`exists_sylow_eq_zpowers_sup`).  Hence if `z` also commutes with `y₁, y₂` that do
not commute with each other, every normal `p`-subgroup lies in `⟨z⟩` (`normal_pGroup_le_zpowers`, and
the ambient version `…_of_le`).  This is the group-theoretic core of 7S-6.
-/

public section

namespace CFSG.LeanEval.Ore

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- If `z` and `y` are commuting elements of order `p`, `y ∉ ⟨z⟩`, and `p ^ 3 ∤ |G|`, then
`⟨z⟩ ⊔ ⟨y⟩` is a Sylow `p`-subgroup of `G`. -/
theorem exists_sylow_eq_zpowers_sup {p : ℕ} [Fact p.Prime] (hcard : ¬ p ^ 3 ∣ Nat.card G)
    {z y : G} (hz : orderOf z = p) (hy : orderOf y = p) (hc : Commute z y)
    (hyz : y ∉ zpowers z) :
    ∃ Q : Sylow p G, (Q : Subgroup G) = zpowers z ⊔ zpowers y ∧
      Nat.card (zpowers z ⊔ zpowers y : Subgroup G) = p ^ 2 := by
  have hpr : p.Prime := Fact.out
  have hAle : zpowers z ≤ centralizer ({z} : Set G) := by
    rw [zpowers_le]; exact mem_centralizer_iff.mpr (by simp)
  have hBle : zpowers y ≤ centralizer ({z} : Set G) := by
    rw [zpowers_le]; exact mem_centralizer_iff.mpr (by simpa using hc.symm.eq.symm)
  have hsupc : zpowers z ⊔ zpowers y ≤ centralizer ({z} : Set G) := sup_le hAle hBle
  have hApg : IsPGroup p (zpowers z) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hz, pow_one]
  have hBpg : IsPGroup p (zpowers y) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, hy, pow_one]
  have hnorm : zpowers y ≤ normalizer ((zpowers z : Subgroup G) : Set G) := by
    rw [zpowers_le, mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hh
      have : y * z ^ k * y⁻¹ = z ^ k := mul_inv_eq_iff_eq_mul.mpr (hc.symm.zpow_right k).eq
      rw [this]; exact hh
    · intro hh
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hh
      have : y * z ^ k * y⁻¹ = z ^ k := mul_inv_eq_iff_eq_mul.mpr (hc.symm.zpow_right k).eq
      have h1 : h = y⁻¹ * z ^ k * y := by rw [hk]; group
      have h2 : y⁻¹ * z ^ k = z ^ k * y⁻¹ := (hc.symm.zpow_right k).inv_left.eq
      rw [h1, h2, inv_mul_cancel_right]
      exact mem_zpowers_iff.mpr ⟨k, rfl⟩
  have hP : IsPGroup p ↥(zpowers z ⊔ zpowers y) := hApg.to_sup_of_normal_left' hBpg hnorm
  obtain ⟨Q, hQ⟩ := hP.exists_le_sylow
  obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
  obtain ⟨j, hj⟩ := hP.exists_card_eq
  have hk2 : k ≤ 2 := by
    by_contra h
    apply hcard
    have : p ^ 3 ∣ p ^ k := pow_dvd_pow p (by omega)
    exact this.trans (hk ▸ Subgroup.card_subgroup_dvd_card (Q : Subgroup G))
  have hA : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, hz]
  have hAB : zpowers z ≤ zpowers z ⊔ zpowers y := le_sup_left
  have hj2 : 2 ≤ j := by
    by_contra h
    have hle : Nat.card ↥(zpowers z ⊔ zpowers y) ≤ Nat.card (zpowers z) := by
      rw [hj, hA]
      calc p ^ j ≤ p ^ 1 := Nat.pow_le_pow_right hpr.pos (by omega)
        _ = p := pow_one p
    have heq := Subgroup.eq_of_le_of_card_ge hAB hle
    apply hyz
    rw [heq]; exact mem_sup_right (mem_zpowers y)
  have hjle : Nat.card ↥(zpowers z ⊔ zpowers y) ≤ Nat.card Q := Subgroup.card_le_of_le hQ
  rw [hj, hk] at hjle
  have hj2' : j ≤ 2 := ((Nat.pow_le_pow_iff_right hpr.one_lt).mp hjle).trans hk2
  have hj_eq : j = 2 := le_antisymm hj2' hj2
  refine ⟨Q, ?_, by rw [hj, hj_eq]⟩
  refine (Subgroup.eq_of_le_of_card_ge hQ ?_).symm
  rw [hk, hj, hj_eq]
  exact Nat.pow_le_pow_right hpr.pos hk2

/-- A normal `p`-subgroup of `G` lies in `⟨z⟩`, given `y₁, y₂` of order `p` commuting with `z` but
not with each other, and `p ^ 3 ∤ |G|`. -/
theorem normal_pGroup_le_zpowers {p : ℕ} [Fact p.Prime] (hcard : ¬ p ^ 3 ∣ Nat.card G)
    {z y₁ y₂ : G} (hz : orderOf z = p) (hy₁ : orderOf y₁ = p) (hy₂ : orderOf y₂ = p)
    (h1 : Commute z y₁) (h2 : Commute z y₂) (h12 : ¬ Commute y₁ y₂)
    (N : Subgroup G) [N.Normal] (hN : IsPGroup p N) : N ≤ zpowers z := by
  have hpr : p.Prime := Fact.out
  -- `y_i ∉ ⟨z⟩`
  have hy1 : y₁ ∉ zpowers z := by
    intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
    exact h12 (h2.zpow_left k)
  have hy2 : y₂ ∉ zpowers z := by
    intro h
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
    exact h12 (h1.symm.zpow_right k)
  obtain ⟨Q₁, hQ₁, hc₁⟩ := exists_sylow_eq_zpowers_sup hcard hz hy₁ h1 hy1
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_sylow_eq_zpowers_sup hcard hz hy₂ h2 hy2
  have hN1 : N ≤ zpowers z ⊔ zpowers y₁ := hQ₁ ▸ hN.le_sylow_of_normal Q₁
  have hN2 : N ≤ zpowers z ⊔ zpowers y₂ := hQ₂ ▸ hN.le_sylow_of_normal Q₂
  refine le_trans (le_inf hN1 hN2) ?_
  set A := zpowers z with hAdef
  set P₁ := zpowers z ⊔ zpowers y₁ with hP₁
  set P₂ := zpowers z ⊔ zpowers y₂ with hP₂
  have hA : Nat.card A = p := by rw [hAdef, Nat.card_zpowers, hz]
  have hAI : A ≤ P₁ ⊓ P₂ := le_inf le_sup_left le_sup_left
  have hdvd : Nat.card ↥(P₁ ⊓ P₂) ∣ p ^ 2 := hc₁ ▸ Subgroup.card_dvd_of_le inf_le_left
  have hpA : p ∣ Nat.card ↥(P₁ ⊓ P₂) := hA ▸ Subgroup.card_dvd_of_le hAI
  obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hpr).mp hdvd
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hci
    rw [hci] at hpA
    exact hpr.one_lt.ne' (Nat.dvd_one.mp hpA)
  have hi1 : i = 1 ∨ i = 2 := by omega
  rcases hi1 with rfl | rfl
  · have := Subgroup.eq_of_le_of_card_ge hAI (by rw [hci, hA, pow_one])
    exact this.symm.le
  · exfalso
    have e1 : P₁ ⊓ P₂ = P₁ := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hci, hc₁])
    have e2 : P₁ ⊓ P₂ = P₂ := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hci, hc₂])
    have hP12 : P₂ ≤ P₁ := e2.symm.le.trans e1.le
    have hy2P : y₂ ∈ P₁ := hP12 (mem_sup_right (mem_zpowers y₂))
    have hP1c : P₁ ≤ centralizer ({y₁} : Set G) := by
      refine sup_le ?_ ?_
      · rw [zpowers_le]; exact mem_centralizer_iff.mpr (by simpa using h1.eq.symm)
      · rw [zpowers_le]; exact mem_centralizer_iff.mpr (by simp)
    have := mem_centralizer_iff.mp (hP1c hy2P) y₁ (by simp)
    exact h12 this

/-- Ambient version: `K ≤ G` a subgroup with `p ^ 3 ∤ |K|`, and `N ≤ K` a `p`-subgroup normalised
by `K`. -/
theorem normal_pGroup_le_zpowers_of_le {p : ℕ} [Fact p.Prime] (K : Subgroup G)
    (hcard : ¬ p ^ 3 ∣ Nat.card K) {z y₁ y₂ : G} (hzK : z ∈ K) (hy₁K : y₁ ∈ K) (hy₂K : y₂ ∈ K)
    (hz : orderOf z = p) (hy₁ : orderOf y₁ = p) (hy₂ : orderOf y₂ = p)
    (h1 : Commute z y₁) (h2 : Commute z y₂) (h12 : ¬ Commute y₁ y₂)
    (N : Subgroup G) (hNK : N ≤ K) (hnorm : ∀ k ∈ K, ∀ n ∈ N, k * n * k⁻¹ ∈ N)
    (hN : IsPGroup p N) : N ≤ zpowers z := by
  let N' : Subgroup K := N.subgroupOf K
  haveI : N'.Normal := ⟨fun n hn g => hnorm g g.2 n hn⟩
  have hN' : IsPGroup p N' := by
    intro n
    obtain ⟨k, hk⟩ := hN ⟨n.1.1, n.2⟩
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
  have key := normal_pGroup_le_zpowers (G := K) hcard (z := ⟨z, hzK⟩) (y₁ := ⟨y₁, hy₁K⟩)
    (y₂ := ⟨y₂, hy₂K⟩) (by rw [Subgroup.orderOf_mk, hz]) (by rw [Subgroup.orderOf_mk, hy₁])
    (by rw [Subgroup.orderOf_mk, hy₂])
    (Subtype.ext h1.eq) (Subtype.ext h2.eq) (fun h => h12 (congrArg Subtype.val h)) N' hN'
  intro n hn
  have := key (show (⟨n, hNK hn⟩ : K) ∈ N' from hn)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp this
  exact mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩

end CFSG.LeanEval.Ore
