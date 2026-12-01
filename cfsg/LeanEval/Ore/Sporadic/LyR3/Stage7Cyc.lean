module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Mathlib.GroupTheory.CyclicPrimeExponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Small cyclic-group helpers for stage 7
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

variable {G : Type*} [Group G]

/-- two elements of a common cyclic subgroup, `a` of prime order `p`, `b` with `b^p = 1`: `b ∈ ⟨a⟩` -/
theorem mem_zpowers_of_prime_dvd [Finite G] {p : ℕ} (hp : p.Prime) {y a b : G}
    (hay : a ∈ zpowers y) (hby : b ∈ zpowers y) (ha : a ^ p = 1) (ha1 : a ≠ 1) (hb : b ^ p = 1) :
    b ∈ zpowers a := by
  have := CFSG.GroupTheory.mem_zpowers_of_pow_eq_one_of_prime (G := ↥(zpowers y)) hp
    (a := ⟨a, hay⟩) (b := ⟨b, hby⟩) (Subtype.ext ha) (fun h => ha1 (congrArg Subtype.val h))
    (Subtype.ext hb)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩

theorem commute_of_mem_zpowers {y a b : G} (ha : a ∈ zpowers y) (hb : b ∈ zpowers y) :
    Commute a b := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  exact (Commute.refl y).zpow_zpow i j

theorem orderOf_dvd_card_centralizer [Finite G] {a b : G} (h : Commute a b) :
    orderOf b ∣ Nat.card (centralizer ({a} : Set G)) := by
  have hm : b ∈ centralizer ({a} : Set G) :=
    mem_centralizer_iff.2 (fun h' hh => by rw [Set.mem_singleton_iff] at hh; rw [hh]; exact h.eq)
  have := orderOf_dvd_natCard (⟨b, hm⟩ : ↥(centralizer ({a} : Set G)))
  rwa [Subgroup.orderOf_mk] at this

theorem conj_mem_zpowers {h x : G} (hx : x ∈ zpowers h) (M : G) :
    M * x * M⁻¹ ∈ zpowers (M * h * M⁻¹) := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact Subgroup.mem_zpowers_iff.2 ⟨i, by rw [conj_zpow]⟩

theorem conj_zpowers_back {g0 x : G} (c : G) (hx : x ∈ zpowers (c⁻¹ * g0 * c)) :
    c * x * c⁻¹ ∈ zpowers g0 := by
  have := conj_mem_zpowers hx c
  simpa [mul_assoc] using this

theorem mem_zpowers_of_le_of_orderOf_eq [Finite G] {a b : G} (hle : zpowers a ≤ zpowers b)
    (ho : orderOf a = orderOf b) : b ∈ zpowers a := by
  have heq : zpowers a = zpowers b := by
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, ho]
  rw [heq]; exact Subgroup.mem_zpowers b

theorem orderOf_conj_eq_s7 (M h : G) : orderOf (M * h * M⁻¹) = orderOf h :=
  orderOf_injective (MulAut.conj M).toMonoidHom (MulAut.conj M).injective h

end CFSG.LeanEval.Ore.LyR3
