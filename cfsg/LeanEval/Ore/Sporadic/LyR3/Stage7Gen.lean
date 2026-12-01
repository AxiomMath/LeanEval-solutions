module

public import LeanEval.Ore.Sporadic.LyR3.Stage7Aux
public import Mathlib.Tactic.NormNum.Prime
public import LeanEval.Ore.Sporadic.Local.Cyclic
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Stage 7 (generic): odd-order elements of `C(t₇)` with primes `≤ 7` lie in a conjugate of `⟨g₀⟩`

`g₀` of order 21 (so `t₀ = g₀³` has order 7 and `u₀ = g₀⁷` order 3); `z`, `w` the standard 3A, 3B elements
(`C(z)/⟨z⟩` plays the role of `McL`). Hypotheses are exactly the facts used in the proof.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

/-- the quotient `C(z)/⟨z⟩` -/
abbrev CQ {G : Type*} [Group G] (z : G) : Type _ :=
  ↥(centralizer ({z} : Set G)) ⧸
    zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))

/-- Facts about the standard 3A element `z`: lifting through `C(z)/⟨z⟩`. For `σ, σ0` of order 7 in `C(z)`
there is `m ∈ C(z)` with `m σ m⁻¹ = σ0^k`, `0 < k < 7`, provided `7 ∥ |C(z)/⟨z⟩|`. -/
theorem seven_conj_in_centralizer {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (h7 : 7 ∣ Nat.card (CQ z)) (h49 : ¬ 7 ^ 2 ∣ Nat.card (CQ z))
    {σ σ0 : ↥(centralizer ({z} : Set G))} (hσ : orderOf σ = 7) (hσ0 : orderOf σ0 = 7) :
    ∃ (m : ↥(centralizer ({z} : Set G))) (k : ℕ), 0 < k ∧ k < 7 ∧ m * σ * m⁻¹ = σ0 ^ k := by
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, mem_centralizer_singleton_iff.2 rfl⟩ with hzc
  have hzc3 : orderOf zc = 3 := by rw [hzc, Subgroup.orderOf_mk]; exact hz3
  -- images have order 7
  have himg : ∀ τ : ↥(centralizer ({z} : Set G)), orderOf τ = 7 →
      orderOf (τ : CQ z) = 7 := by
    intro τ hτ
    have hd : orderOf (τ : CQ z) ∣ 7 := by
      rw [← hτ]; exact orderOf_map_dvd (QuotientGroup.mk' _) τ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hd with h | h
    · exfalso
      have hmem : τ ∈ zpowers zc := (QuotientGroup.eq_one_iff τ).1 (orderOf_eq_one_iff.1 h)
      have hdv : orderOf τ ∣ orderOf zc := orderOf_dvd_of_mem_zpowers hmem
      rw [hτ, hzc3] at hdv
      omega
    · exact h
  obtain ⟨x, k, hk0, hk7, hx⟩ := exists_conj_eq_pow (G := CQ z) (by norm_num) h7 h49
    (himg σ0 hσ0) (himg σ hσ)
  have hzcomm : ∀ y : ↥(centralizer ({z} : Set G)), y * zc = zc * y := fun y =>
    Subtype.ext (mem_centralizer_singleton_iff.1 y.2)
  obtain ⟨m, hm⟩ := lift_conj_seven zc hzc3 hzcomm hσ0 hσ x k hx
  exact ⟨m, k, hk0, hk7, hm⟩

/-- the image in `C(z)/⟨z⟩` of an element of order 7 has order 7 -/
theorem orderOf_mk_seven {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) {τ : ↥(centralizer ({z} : Set G))} (hτ : orderOf τ = 7) :
    orderOf (τ : CQ z) = 7 := by
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, mem_centralizer_singleton_iff.2 rfl⟩ with hzc
  have hzc3 : orderOf zc = 3 := by rw [hzc, Subgroup.orderOf_mk]; exact hz3
  have hd : orderOf (τ : CQ z) ∣ 7 := by
    rw [← hτ]; exact orderOf_map_dvd (QuotientGroup.mk' _) τ
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hd with h | h
  · exfalso
    have hmem : τ ∈ zpowers zc := (QuotientGroup.eq_one_iff τ).1 (orderOf_eq_one_iff.1 h)
    have hdv : orderOf τ ∣ orderOf zc := orderOf_dvd_of_mem_zpowers hmem
    rw [hτ, hzc3] at hdv
    omega
  · exact h

/-- no element `v` of order 9 with `v³ ∈ ⟨z⟩` commutes with an element `σ` of order 7 in `C(z)`,
provided no element of order 7 of `C(z)/⟨z⟩` has a centraliser of order divisible by 3. -/
theorem false_of_order_nine {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (hq3 : ∀ q : CQ z, orderOf q = 7 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    {σ v : ↥(centralizer ({z} : Set G))} (hσ : orderOf σ = 7)
    (hv9 : orderOf v = 9) (hv3 : v ^ 3 ∈ zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ :
      ↥(centralizer ({z} : Set G)))) (hc : Commute σ v) : False := by
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, mem_centralizer_singleton_iff.2 rfl⟩ with hzc
  have hzc3 : orderOf zc = 3 := by rw [hzc, Subgroup.orderOf_mk]; exact hz3
  have hv3' : (v : CQ z) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hv3
  have hv1 : (v : CQ z) ≠ 1 := by
    intro h
    have hmem : v ∈ zpowers zc := (QuotientGroup.eq_one_iff v).1 h
    have hdv : orderOf v ∣ orderOf zc := orderOf_dvd_of_mem_zpowers hmem
    rw [hv9, hzc3] at hdv
    omega
  have hord3 : orderOf (v : CQ z) = 3 := orderOf_eq_prime hv3' hv1
  have hm : (v : CQ z) ∈ centralizer ({(σ : CQ z)} : Set (CQ z)) :=
    mem_centralizer_iff.2 (fun h hh => by
      rw [Set.mem_singleton_iff] at hh; rw [hh]; exact (hc.map (QuotientGroup.mk' _)).eq)
  have h1 := orderOf_dvd_natCard (⟨(v : CQ z), hm⟩ : ↥(centralizer ({(σ : CQ z)} : Set (CQ z))))
  rw [Subgroup.orderOf_mk, hord3] at h1
  exact hq3 _ (orderOf_mk_seven z hz3 hσ) h1

end CFSG.LeanEval.Ore.LyR3
