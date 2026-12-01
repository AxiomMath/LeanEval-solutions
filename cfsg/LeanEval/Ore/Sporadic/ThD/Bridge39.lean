module

public import LeanEval.Ore.Sporadic.ThD.Bridge
public import Mathlib.GroupTheory.Sylow

/-!
# Th, Ore: existence of elements of order 39 (`39a`, `39b`)

Generic Sylow argument: if `y` has order 13 in a finite group `G` of order `|Th|` with `|C(y)| ≤ 39`, then
`3 ∣ |C(y)|` (the Sylow 13-subgroup `⟨y⟩` has `n_13 ≡ 1 mod 13` conjugates, which forces `|C(y)| = 39`),
hence `C(y)` contains an element `z` of order `3`, and `y z` has order `39`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open Subgroup

theorem sylow13_data {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 90745943887872000)
    (y : G) (hy : orderOf y = 13) (hC : Nat.card (centralizer ({y} : Set G)) ≤ 39) :
    Nat.card (centralizer ({y} : Set G)) = 39 ∧
      Nat.card (normalizer (zpowers y : Set G)) = 468 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hfac : (Nat.card G).factorization 13 = 1 := by
    rw [hG, show (90745943887872000 : ℕ) = 13 * 6980457222144000 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  let Q : Sylow 13 G := Sylow.ofCard (zpowers y) (by rw [Nat.card_zpowers, hy, hfac, pow_one])
  have hmod := card_sylow_modEq_one 13 G
  have hidx : Nat.card (Sylow 13 G) = (normalizer (zpowers y : Set G)).index :=
    Q.card_eq_index_normalizer
  set H : Subgroup G := normalizer (zpowers y : Set G) with hH
  set Cy : Subgroup G := centralizer ({y} : Set G) with hCy
  have hHG : Nat.card H * Nat.card (Sylow 13 G) = Nat.card G := by
    rw [hidx]; exact Subgroup.card_mul_index H
  have key : ∀ x ∈ Cy, ∀ h ∈ zpowers y, x * h * x⁻¹ = h := by
    intro x hx h hh
    rw [hCy, mem_centralizer_singleton_iff] at hx
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hh
    have hc : Commute x y := hx
    have := (hc.zpow_right n).eq
    rw [this]; group
  have hCH : Cy ≤ H := by
    intro x hx
    rw [hH, mem_normalizer_iff]
    intro h
    constructor
    · intro hh; rw [key x hx h hh]; exact hh
    · intro hh
      have e := key x⁻¹ (Subgroup.inv_mem _ hx) _ hh
      have e2 : h = x * h * x⁻¹ := by simpa [mul_assoc] using e
      rw [e2]; exact hh
  let φ := normalizerMonoidHom (zpowers y)
  have hker : φ.ker = Cy.subgroupOf H := by
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, mem_subgroupOf, hCy, mem_centralizer_singleton_iff]
    constructor
    · intro h1
      have h2 := congrArg (fun f : MulAut (zpowers y) => ((f ⟨y, mem_zpowers y⟩ : zpowers y) : G)) h1
      have h3 : x * y * x⁻¹ = y := h2
      exact mul_inv_eq_iff_eq_mul.1 h3
    · intro h1
      have hxC : x ∈ Cy := by rw [hCy, mem_centralizer_singleton_iff]; exact h1
      ext p
      exact key x hxC p p.2
  have e1 : Nat.card H = Nat.card (H ⧸ φ.ker) * Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have e2 : Nat.card (H ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have e3 : Nat.card φ.range ∣ 12 := by
    have h12 : Nat.card (MulAut (zpowers y)) = 12 := by
      haveI : IsCyclic (zpowers y) := inferInstance
      rw [IsCyclic.card_mulAut, Nat.card_zpowers, hy]; decide
    rw [← h12]; exact Subgroup.card_subgroup_dvd_card _
  have e4 : Nat.card φ.ker = Nat.card Cy := by
    rw [hker]; exact Nat.card_congr (subgroupOfEquivOfLe hCH).toEquiv
  have hy13 : 13 ∣ Nat.card Cy := by
    have hyC : y ∈ Cy := by rw [hCy, mem_centralizer_singleton_iff]
    rw [← hy]; exact Subgroup.orderOf_dvd_natCard Cy hyC
  have hcpos : 0 < Nat.card Cy := Nat.card_pos
  rw [e2, e4] at e1
  have hmod' := hmod
  unfold Nat.ModEq at hmod'
  generalize Nat.card Cy = c at *
  generalize Nat.card φ.range = k at *
  generalize Nat.card (Sylow 13 G) = n at *
  generalize Nat.card H = h at *
  have hk12 : k ≤ 12 := Nat.le_of_dvd (by norm_num) e3
  obtain ⟨c', rfl⟩ := hy13
  have hc3 : c' ≤ 3 := by omega
  rw [hG] at hHG
  subst e1
  interval_cases c' <;> interval_cases k <;> omega

theorem three_dvd_centralizer {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 90745943887872000)
    (y : G) (hy : orderOf y = 13) (hC : Nat.card (centralizer ({y} : Set G)) ≤ 39) :
    3 ∣ Nat.card (centralizer ({y} : Set G)) := by
  rw [(sylow13_data hG y hy hC).1]; norm_num

theorem exists_order_39 {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 90745943887872000)
    (y : G) (hy : orderOf y = 13) (hC : Nat.card (centralizer ({y} : Set G)) ≤ 39) :
    ∃ g : G, orderOf g = 39 := by
  have h3 := three_dvd_centralizer hG y hy hC
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨⟨z, hzC⟩, hz⟩ := exists_prime_orderOf_dvd_card' (G := ↥(centralizer ({y} : Set G))) 3 h3
  have hzo : orderOf z = 3 := by
    have := Subgroup.orderOf_coe (⟨z, hzC⟩ : ↥(centralizer ({y} : Set G)))
    exact this.trans hz
  have hcomm : Commute z y := by
    rw [mem_centralizer_singleton_iff] at hzC; exact hzC
  refine ⟨z * y, ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hzo, hy]; norm_num), hzo, hy]

theorem card_centralizer_pow_le {G : Type*} [Group G] [Finite G] (g : G) (n : ℕ) :
    Nat.card (centralizer ({g} : Set G)) ≤ Nat.card (centralizer ({g ^ n} : Set G)) := by
  refine Subgroup.card_le_of_le fun x hx => ?_
  rw [mem_centralizer_singleton_iff] at hx ⊢
  exact ((show Commute x g from hx).pow_right n).eq

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel in
set_option maxRecDepth 100000 in
theorem card_cent_13_le (z : ThG) (hz : orderOf z = 13) :
    Nat.card (Subgroup.centralizer ({z} : Set ThG)) ≤ 39 := by
  have h1 := CertificateChecks.KernelThCent.card_centralizer_13_le Certificates.th_kernel_facts_ok
    (thEquivJ z) (by rw [orderOf_thEquivJ]; exact hz)
  rw [card_cent_thEquivJ] at h1
  exact h1

/-- `39a`, `39b`: an element of order 39 (Sylow argument on `C(13A)`) and its inverse; the bound
`|C| ≤ 39` follows from `C(g) ≤ C(g³)` and the corpus bound for order 13. -/
theorem rep_39 : HasRep 46 ∧ HasRep 47 := by
  haveI := finite_thG
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 13
    (by rw [card_thG]; norm_num : 13 ∣ Nat.card ThG)
  obtain ⟨g, hg⟩ := exists_order_39 card_thG y hy (card_cent_13_le y hy)
  have hg3 : orderOf (g ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hg]; norm_num
  have hb : Nat.card (Subgroup.centralizer ({g} : Set ThG)) ≤ 39 :=
    (card_centralizer_pow_le g 3).trans (card_cent_13_le _ hg3)
  refine ⟨⟨g, RepSpec.of_none (by decide) ⟨by simpa [ord] using hg, by simpa [cc] using hb⟩⟩,
    ⟨g⁻¹, RepSpec.of_none (by decide) ⟨by rw [orderOf_inv]; simpa [ord] using hg, ?_⟩⟩⟩
  rw [card_centralizer_inv]; simpa [cc] using hb

end CFSG.LeanEval.Ore.ThD
