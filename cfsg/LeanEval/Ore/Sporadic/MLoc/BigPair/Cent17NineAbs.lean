module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Abstract lemmas for `9 ∤ |C(y)|`, `y` of order 17
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

section Abstract

variable {M : Type*} [Group M] [Finite M]

/-- a central element of order `3` of a Sylow 3-subgroup of `C(y)` when `9 ∣ |C(y)|` -/
theorem exists_central_three {y : M} (h9 : 9 ∣ Nat.card (centralizer {y} : Subgroup M)) :
    ∃ u : M, orderOf u = 3 ∧ u * y = y * u ∧
      9 ∣ Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set C : Subgroup M := centralizer {y}
  obtain ⟨T0⟩ : Nonempty (Sylow 3 C) := inferInstance
  have h9T : 9 ∣ Nat.card (T0 : Subgroup C) := by
    simpa using T0.pow_dvd_card_of_pow_dvd_card (n := 2) (by simpa using h9)
  have hT3 : IsPGroup 3 (T0 : Subgroup C) := T0.isPGroup
  haveI : Nontrivial (T0 : Subgroup C) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have := Nat.le_of_dvd Nat.card_pos h9T
    omega
  haveI := hT3.center_nontrivial
  obtain ⟨w, hw1⟩ := exists_ne (1 : center (T0 : Subgroup C))
  have hw0 : orderOf (w : T0) ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hT3) (w : T0)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hw1
    exact Subtype.ext (orderOf_eq_one_iff.mp (by simpa using hk))
  have h3w : 3 ∣ orderOf (w : T0) := by rw [hk]; exact dvd_pow_self 3 hk0
  set u' : T0 := (w : T0) ^ (orderOf (w : T0) / 3) with hu'
  have hu'ord : orderOf u' = 3 := orderOf_pow_orderOf_div hw0 h3w
  have hu'c : ∀ t : T0, t * u' = u' * t := fun t =>
    ((Commute.pow_right (show Commute t (w : T0) from mem_center_iff.mp w.2 t) _)).eq
  set u : M := (((u' : T0) : C) : M) with hu
  have huord : orderOf u = 3 := by
    rw [hu, Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hu'ord
  have huC : u ∈ C := ((u' : T0) : C).2
  have huy : u * y = y * u := by
    have := huC; rw [Subgroup.mem_centralizer_singleton_iff] at this; exact this
  refine ⟨u, huord, huy, ?_⟩
  set S : Subgroup M := (T0 : Subgroup C).map C.subtype
  have hSD : S ≤ centralizer {u} ⊓ centralizer {y} := by
    rintro _ ⟨t, ht, rfl⟩
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_centralizer_singleton_iff]
      have := congrArg (fun x : T0 => (((x : T0) : C) : M)) (hu'c ⟨t, ht⟩)
      exact this
    · rw [mem_centralizer_singleton_iff]
      have := t.2; rw [Subgroup.mem_centralizer_singleton_iff] at this; exact this
  have hScard : Nat.card S = Nat.card (T0 : Subgroup C) :=
    Subgroup.card_map_of_injective C.subtype_injective
  exact h9T.trans (hScard ▸ Subgroup.card_dvd_of_le hSD)

/-- `|C(u) ∩ C(y)|` bound from a cover `C(u) → J` with kernel in `⟨u⟩` -/
theorem card_cent_le_of_cover_p {J : Type*} [Group J] [Finite J] {y u : M} {p : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3)
    (hy : orderOf y = p) (hu : orderOf u = 3) (huy : u * y = y * u)
    (φ : centralizer ({u} : Set M) →* J)
    (hker : ∀ k : centralizer ({u} : Set M), φ k = 1 → (k : M) ∈ zpowers u)
    (hJ : ∀ x : J, orderOf x = p → Nat.card (centralizer {x}) ≤ p) :
    Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) ≤ 3 * p := by
  have hyK : y ∈ centralizer ({u} : Set M) := by rw [mem_centralizer_singleton_iff]; exact huy.symm
  set y' : centralizer ({u} : Set M) := ⟨y, hyK⟩
  set Dk : Subgroup (centralizer ({u} : Set M)) :=
    (centralizer {y}).subgroupOf (centralizer ({u} : Set M))
  have hcard : Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) = Nat.card Dk := by
    rw [inf_comm, ← Subgroup.subgroupOf_map_subtype,
      Subgroup.card_map_of_injective (centralizer ({u} : Set M)).subtype_injective]
  rw [hcard]
  let ψ : Dk →* J := φ.comp Dk.subtype
  have hφy : orderOf (φ y') = p := by
    have hd : orderOf (φ y') ∣ p := by
      have h1 := orderOf_map_dvd φ y'
      rwa [← Subgroup.orderOf_coe y', show ((y' : M)) = y from rfl, hy] at h1
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exfalso
      have hm := hker y' (orderOf_eq_one_iff.mp h)
      have h1 : orderOf y ∣ 3 := hu ▸ (Subgroup.orderOf_dvd_natCard _ hm).trans
        (by rw [Nat.card_zpowers])
      rw [hy] at h1
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h1)
    · exact h
  have hrange : Nat.card ψ.range ≤ p := by
    have hle : ψ.range ≤ centralizer {φ y'} := by
      rintro _ ⟨d, rfl⟩
      rw [mem_centralizer_singleton_iff]
      have hd : ((d : centralizer ({u} : Set M)) : M) * y = y * (d : centralizer ({u} : Set M)) := by
        have := d.2; rw [Subgroup.mem_subgroupOf, mem_centralizer_singleton_iff] at this
        exact this
      have hd' : (d : centralizer ({u} : Set M)) * y' = y' * (d : centralizer ({u} : Set M)) := Subtype.ext hd
      change φ (d : centralizer ({u} : Set M)) * φ y' = φ y' * φ (d : centralizer ({u} : Set M))
      rw [← map_mul, ← map_mul, hd']
    exact (Subgroup.card_le_of_le hle).trans (hJ _ hφy)
  have hkerc : Nat.card ψ.ker ≤ 3 := by
    have hinj : Function.Injective (fun k : ψ.ker =>
        (⟨(((k : Dk) : centralizer ({u} : Set M)) : M), hker _ k.2⟩ : zpowers u)) := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext (Subtype.ext this))
    calc Nat.card ψ.ker ≤ Nat.card (zpowers u) := Nat.card_le_card_of_injective _ hinj
      _ = 3 := by rw [Nat.card_zpowers, hu]
  have hsplit : Nat.card Dk = Nat.card ψ.range * Nat.card ψ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
  rw [hsplit]
  nlinarith

end Abstract

end CFSG.LeanEval.Ore.M.BigPair
