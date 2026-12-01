module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# (13,29): the 3-part of `C(y29)`

If `u` of order 3 commutes with `y` of order 29 and `|C(u) ∩ C(y)| ≤ 87`, then `9 ∤ |C(y)|`
(a Sylow 3-subgroup `T ∋ u` of `C(y)` has `C_T(u)` of order `3`, so `Z(T) = <u>` and `T = <u>`).
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

open Subgroup

variable {M : Type*} [Group M] [Finite M]

theorem not_nine_dvd_card_centralizer {y u : M} (hy : orderOf y = 29) (hu : orderOf u = 3)
    (huy : u * y = y * u)
    (hD : Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) ≤ 87) :
    ¬ 9 ∣ Nat.card (centralizer {y} : Subgroup M) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set C : Subgroup M := centralizer {y}
  set D : Subgroup M := centralizer {u} ⊓ centralizer {y}
  have huC : u ∈ C := by rw [mem_centralizer_singleton_iff]; exact huy
  have hyD : y ∈ D := Subgroup.mem_inf.mpr ⟨by rw [mem_centralizer_singleton_iff]; exact huy.symm,
    by rw [mem_centralizer_singleton_iff]⟩
  have h29D : 29 ∣ Nat.card D := hy ▸ Subgroup.orderOf_dvd_natCard D hyD
  have h9D : ¬ 9 ∣ Nat.card D := by
    intro h9
    obtain ⟨j, hj⟩ := h29D
    have hpos : 0 < Nat.card D := Nat.card_pos
    have : j ≤ 3 := by omega
    interval_cases j <;> omega
  intro h9
  -- a Sylow 3-subgroup of `C` containing `u`
  set u' : C := ⟨u, huC⟩
  have hu'3 : IsPGroup 3 (zpowers u') := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, pow_one, ← hu, ← Subgroup.orderOf_coe]
  obtain ⟨T0, hT0⟩ := hu'3.exists_le_sylow
  set T : Subgroup M := (T0 : Subgroup C).map C.subtype
  have hTcard : Nat.card T = Nat.card (T0 : Subgroup C) :=
    Nat.card_congr ((T0 : Subgroup C).equivMapOfInjective C.subtype C.subtype_injective).toEquiv.symm
  have h9T : 9 ∣ Nat.card T := by
    rw [hTcard]
    simpa using T0.pow_dvd_card_of_pow_dvd_card (n := 2) (by simpa using h9)
  have huT : u ∈ T := ⟨u', hT0 (mem_zpowers u'), rfl⟩
  have hTC : T ≤ C := Subgroup.map_subtype_le _
  have hT3 : IsPGroup 3 T := T0.isPGroup.map C.subtype
  -- `S = C_T(u)` has order dividing `3`
  set S : Subgroup M := T ⊓ centralizer {u}
  have hSD : S ≤ D := fun w hw => Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hw).2,
    hTC (Subgroup.mem_inf.mp hw).1⟩
  have hS3 : Nat.card S ∣ 3 := by
    obtain ⟨k, hk⟩ := (hT3.to_le (inf_le_left : S ≤ T)).exists_card_eq
    have hdvd : Nat.card S ∣ Nat.card D := Subgroup.card_dvd_of_le hSD
    rw [hk] at hdvd ⊢
    have : k ≤ 1 := by
      by_contra hc
      exact h9D ((pow_dvd_pow 3 (show 2 ≤ k by omega)).trans hdvd)
    interval_cases k <;> simp
  have huS : u ∈ S := Subgroup.mem_inf.mpr ⟨huT, by rw [mem_centralizer_singleton_iff]⟩
  -- the centre of `T`
  haveI : Nontrivial T := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    have := Nat.le_of_dvd Nat.card_pos h9T
    omega
  have hZ := hT3.center_nontrivial
  obtain ⟨w, hw1⟩ := exists_ne (1 : center T)
  have hwc : ∀ t : T, (w : T) * t = t * (w : T) := fun t => (mem_center_iff.mp w.2 t).symm
  have hwS : ((w : T) : M) ∈ S := by
    refine Subgroup.mem_inf.mpr ⟨(w : T).2, ?_⟩
    rw [mem_centralizer_singleton_iff]
    have := congrArg Subtype.val (hwc ⟨u, huT⟩)
    simpa using this
  have hwne : ((w : T) : M) ≠ 1 := by
    intro h; apply hw1; ext; simpa using h
  -- `S = <w> = <u>`
  have hcardS : Nat.card S = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hS3 with h | h
    · exfalso
      have : Subsingleton S := (Finite.card_le_one_iff_subsingleton).mp h.le
      exact hwne (congrArg Subtype.val (Subsingleton.elim (⟨_, hwS⟩ : S) ⟨1, S.one_mem⟩))
    · exact h
  have hzw : zpowers ((w : T) : M) = S := by
    apply Subgroup.eq_of_le_of_card_ge ((zpowers_le).mpr hwS)
    rw [hcardS, Nat.card_zpowers]
    have hd : orderOf ((w : T) : M) ∣ 3 := hcardS ▸ Subgroup.orderOf_dvd_natCard S hwS
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hwne
    · omega
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hzw ▸ huS : u ∈ zpowers ((w : T) : M))
  -- hence `u` is central in `T`, so `T ≤ S`
  have hTS : T ≤ S := by
    intro t ht
    refine Subgroup.mem_inf.mpr ⟨ht, ?_⟩
    rw [mem_centralizer_singleton_iff, ← hi]
    have h1 : (w : T) ^ i * ⟨t, ht⟩ = ⟨t, ht⟩ * (w : T) ^ i :=
      (Commute.zpow_left (hwc ⟨t, ht⟩) i).eq
    have := congrArg Subtype.val h1
    simpa using this.symm
  have := Subgroup.card_le_of_le hTS
  have := Nat.le_of_dvd (by norm_num) hS3
  have := Nat.le_of_dvd Nat.card_pos h9T
  omega

/-- `hD` from a cover `C(u) → J` with kernel inside `<u>` and `|C_J(x)| ≤ 29` for `x` of order 29
(for `u ~ zetaM`: `coverHom` to `Fi24'` and `card_cent_of_order29`) -/
theorem card_cent_le_of_cover {J : Type*} [Group J] [Finite J] {y u : M}
    (hy : orderOf y = 29) (hu : orderOf u = 3) (huy : u * y = y * u)
    (φ : centralizer ({u} : Set M) →* J)
    (hker : ∀ k : centralizer ({u} : Set M), φ k = 1 → (k : M) ∈ zpowers u)
    (hJ : ∀ x : J, orderOf x = 29 → Nat.card (centralizer {x}) ≤ 29) :
    Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) ≤ 87 := by
  have hyK : y ∈ centralizer ({u} : Set M) := by rw [mem_centralizer_singleton_iff]; exact huy.symm
  set y' : centralizer ({u} : Set M) := ⟨y, hyK⟩
  set Dk : Subgroup (centralizer ({u} : Set M)) :=
    (centralizer {y}).subgroupOf (centralizer ({u} : Set M))
  have hcard : Nat.card (centralizer {u} ⊓ centralizer {y} : Subgroup M) = Nat.card Dk := by
    rw [inf_comm, ← Subgroup.subgroupOf_map_subtype,
      Subgroup.card_map_of_injective (centralizer ({u} : Set M)).subtype_injective]
  rw [hcard]
  let ψ : Dk →* J := φ.comp Dk.subtype
  -- `φ y'` has order 29
  have hφy : orderOf (φ y') = 29 := by
    have hd : orderOf (φ y') ∣ 29 := by
      have h1 := orderOf_map_dvd φ y'
      rwa [← Subgroup.orderOf_coe y', show ((y' : M)) = y from rfl, hy] at h1
    rcases (Nat.dvd_prime (by norm_num)).mp hd with h | h
    · exfalso
      have hm := hker y' (orderOf_eq_one_iff.mp h)
      have h1 : orderOf y ∣ 3 := hu ▸ (Subgroup.orderOf_dvd_natCard _ hm).trans
        (by rw [Nat.card_zpowers])
      rw [hy] at h1; norm_num at h1
    · exact h
  have hrange : Nat.card ψ.range ≤ 29 := by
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

end CFSG.LeanEval.Ore.M.BigPair
