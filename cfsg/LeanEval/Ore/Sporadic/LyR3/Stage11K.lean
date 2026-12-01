module

public import LeanEval.Ore.Sporadic.LyR3.Stage7K

/-!
# Stage 11, `z`-normalised exclusion of elements of order 9 (as for 7, with `11`)
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

/-- the image in `C(z)/⟨z⟩` of an element of order 11 has order 11 -/
theorem orderOf_mk_eleven {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) {τ : ↥(centralizer ({z} : Set G))} (hτ : orderOf τ = 11) :
    orderOf (τ : CQ z) = 11 := by
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, mem_centralizer_singleton_iff.2 rfl⟩ with hzc
  have hzc3 : orderOf zc = 3 := by rw [hzc, Subgroup.orderOf_mk]; exact hz3
  have hd : orderOf (τ : CQ z) ∣ 11 := by
    rw [← hτ]; exact orderOf_map_dvd (QuotientGroup.mk' _) τ
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).1 hd with h | h
  · exfalso
    have hmem : τ ∈ zpowers zc := (QuotientGroup.eq_one_iff τ).1 (orderOf_eq_one_iff.1 h)
    have hdv : orderOf τ ∣ orderOf zc := orderOf_dvd_of_mem_zpowers hmem
    rw [hτ, hzc3] at hdv
    omega
  · exact h

/-- no element `v` of order 9 with `v³ ∈ ⟨z⟩` commutes with an element `σ` of order 11 in `C(z)`,
provided no element of order 11 of `C(z)/⟨z⟩` has a centraliser of order divisible by 3. -/
theorem false_of_order_nine_11 {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (hq3 : ∀ q : CQ z, orderOf q = 11 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    {σ v : ↥(centralizer ({z} : Set G))} (hσ : orderOf σ = 11)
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
  exact hq3 _ (orderOf_mk_eleven z hz3 hσ) h1

theorem k9_11 {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (hq3 : ∀ q : CQ z, orderOf q = 11 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    {h t : G} (hzh : z ∈ zpowers h) (hth : t ∈ zpowers h) (ht7 : orderOf t = 11)
    (h9 : 9 ∣ orderOf h) : False := by
  have hne : orderOf h ≠ 0 := (orderOf_pos h).ne'
  set v := h ^ (orderOf h / 9) with hvdef
  have hv9 : orderOf v = 9 := orderOf_pow_orderOf_div hne h9
  have hvh : v ∈ zpowers h := (zpowers h).pow_mem (Subgroup.mem_zpowers h) _
  have hv3o : orderOf (v ^ 3) = 3 := by
    rw [orderOf_pow_of_dvd (x := v) (n := 3) (by norm_num) (by rw [hv9]; norm_num), hv9]
  have hz1 : z ≠ 1 := by intro h1; rw [h1, orderOf_one] at hz3; omega
  have hz3p : z ^ 3 = 1 := by have := pow_orderOf_eq_one z; rwa [hz3] at this
  have hv3p : (v ^ 3) ^ 3 = 1 := by have := pow_orderOf_eq_one (v ^ 3); rwa [hv3o] at this
  have hvz : v ^ 3 ∈ zpowers z :=
    mem_zpowers_of_prime_dvd (by norm_num) hzh ((zpowers h).pow_mem hvh 3) hz3p hz1 hv3p
  have hcz : ∀ y, y ∈ zpowers h → Commute y z := fun y hy => commute_of_mem_zpowers hy hzh
  have hmz : ∀ y, y ∈ zpowers h → y ∈ centralizer ({z} : Set G) := fun y hy =>
    mem_centralizer_singleton_iff.2 ((hcz y hy).eq)
  set σ : ↥(centralizer ({z} : Set G)) := ⟨t, hmz t hth⟩
  set vv : ↥(centralizer ({z} : Set G)) := ⟨v, hmz v hvh⟩
  refine false_of_order_nine_11 z hz3 hq3 (σ := σ) (v := vv) ?_ ?_ ?_ ?_
  · simpa [σ, Subgroup.orderOf_mk] using ht7
  · simpa [vv, Subgroup.orderOf_mk] using hv9
  · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hvz
    refine Subgroup.mem_zpowers_iff.2 ⟨j, Subtype.ext ?_⟩
    simpa [vv] using hj
  · exact Subtype.ext (commute_of_mem_zpowers hth hvh).eq

end CFSG.LeanEval.Ore.LyR3
