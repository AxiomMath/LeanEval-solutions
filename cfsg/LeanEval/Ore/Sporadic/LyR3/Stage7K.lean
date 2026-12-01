module

public import LeanEval.Ore.Sporadic.LyR3.Stage7Gen
public import LeanEval.Ore.Sporadic.LyR3.Stage7Cyc

/-!
# Stage 7, `z`-normalised steps

`h` is an element whose cyclic group contains the 3A element `z` and an element `t` of order 7.
(a) `9 ∣ orderOf h` is impossible; (b) if `orderOf h = 21` then `h` is `C(z)`-conjugate into `⟨g₀'⟩`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup

theorem k9 {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (hq3 : ∀ q : CQ z, orderOf q = 7 → ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ z))))
    {h t : G} (hzh : z ∈ zpowers h) (hth : t ∈ zpowers h) (ht7 : orderOf t = 7)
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
  refine false_of_order_nine z hz3 hq3 (σ := σ) (v := vv) ?_ ?_ ?_ ?_
  · simpa [σ, Subgroup.orderOf_mk] using ht7
  · simpa [vv, Subgroup.orderOf_mk] using hv9
  · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hvz
    refine Subgroup.mem_zpowers_iff.2 ⟨j, Subtype.ext ?_⟩
    simpa [vv] using hj
  · exact Subtype.ext (commute_of_mem_zpowers hth hvh).eq

theorem k21 {G : Type*} [Group G] [Finite G] (z : G)
    [hN : (zpowers (⟨z, mem_centralizer_singleton_iff.2 rfl⟩ : ↥(centralizer ({z} : Set G)))).Normal]
    (hz3 : orderOf z = 3) (h7 : 7 ∣ Nat.card (CQ z)) (h49 : ¬ 7 ^ 2 ∣ Nat.card (CQ z))
    {h t g0 : G} (hzh : z ∈ zpowers h) (hth : t ∈ zpowers h) (ht7 : orderOf t = 7)
    (hh21 : orderOf h = 21) (hg21 : orderOf g0 = 21) (hg7 : g0 ^ 7 = z) :
    ∃ M : G, M * h * M⁻¹ ∈ zpowers g0 := by
  have ht0 : orderOf (g0 ^ 3) = 7 := by
    rw [orderOf_pow_of_dvd (x := g0) (n := 3) (by norm_num) (by rw [hg21]; norm_num), hg21]
  have hcz : Commute t z := commute_of_mem_zpowers hth hzh
  have hcz0 : Commute (g0 ^ 3) z := by rw [← hg7]; exact (Commute.refl g0).pow_pow 3 7
  set σ : ↥(centralizer ({z} : Set G)) := ⟨t, mem_centralizer_singleton_iff.2 hcz.eq⟩
  set σ0 : ↥(centralizer ({z} : Set G)) := ⟨g0 ^ 3, mem_centralizer_singleton_iff.2 hcz0.eq⟩
  obtain ⟨m, k, hk0, hk7, hm⟩ := seven_conj_in_centralizer z hz3 h7 h49 (σ := σ) (σ0 := σ0)
    (by simpa [σ, Subgroup.orderOf_mk] using ht7) (by simpa [σ0, Subgroup.orderOf_mk] using ht0)
  have hmG : (m : G) * t * (m : G)⁻¹ = (g0 ^ 3) ^ k := by
    simpa [σ, σ0] using congrArg Subtype.val hm
  set M : G := (m : G) with hM
  have hMz : M * z * M⁻¹ = z := by
    have := mem_centralizer_singleton_iff.1 m.2
    rw [hM, this]; group
  refine ⟨M, ?_⟩
  have hz' : z ∈ zpowers (M * h * M⁻¹) := by
    simpa [hMz] using conj_mem_zpowers hzh M
  have ht' : (g0 ^ 3) ^ k ∈ zpowers (M * h * M⁻¹) := hmG ▸ conj_mem_zpowers hth M
  have hk1 : (g0 ^ 3) ^ k ≠ 1 := by
    intro h1
    rw [h1] at hmG
    have : t = 1 := by simpa using hmG
    rw [this, orderOf_one] at ht7; omega
  have hp7' : (g0 ^ 3) ^ 7 = 1 := by
    have := pow_orderOf_eq_one (g0 ^ 3); rwa [ht0] at this
  have hp7 : ((g0 ^ 3) ^ k) ^ 7 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hp7', one_pow]
  have hy : g0 ^ 3 ∈ zpowers ((g0 ^ 3) ^ k) :=
    mem_zpowers_of_prime_dvd (by norm_num : Nat.Prime 7) (y := g0)
      ((zpowers g0).pow_mem ((zpowers g0).pow_mem (Subgroup.mem_zpowers g0) 3) k)
      ((zpowers g0).pow_mem (Subgroup.mem_zpowers g0) 3) hp7 hk1 hp7'
  have ht0H : g0 ^ 3 ∈ zpowers (M * h * M⁻¹) := Subgroup.zpowers_le.2 ht' hy
  have hzH : g0 ^ 7 ∈ zpowers (M * h * M⁻¹) := by rw [hg7]; exact hz'
  have hg0H : g0 ∈ zpowers (M * h * M⁻¹) := by
    have e : g0 = (g0 ^ 3) ^ 5 * ((g0 ^ 7) ^ 2)⁻¹ := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ht0H _) (Subgroup.inv_mem _ (Subgroup.pow_mem _ hzH _))
  exact mem_zpowers_of_le_of_orderOf_eq (Subgroup.zpowers_le.2 hg0H)
    (by rw [orderOf_conj_eq_s7, hg21, hh21])

end CFSG.LeanEval.Ore.LyR3
