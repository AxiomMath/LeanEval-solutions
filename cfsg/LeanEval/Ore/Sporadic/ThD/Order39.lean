module

public import LeanEval.Ore.Sporadic.ThD.Bridge39

/-!
# Th, Ore: two classes of elements of order 39

Generic Sylow argument.  Let `r` have order 39 in a finite group `G` of order `|Th|` such that every element
of order 13 has centraliser of order `≤ 39`.  The normaliser of `⟨r⟩` is contained in `N(⟨r³⟩)`, of order 468,
and contains `⟨r⟩` in the kernel of its action on `⟨r⟩`; so it realises at most `468/39 = 12` of the
`φ(39) = 24` automorphisms of `⟨r⟩`.  Hence some `s = r^j` of order 39 is not conjugate to `r`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open Subgroup

/-- in a finite group, `g` normalises `⟨r⟩` as soon as `g r g⁻¹ ∈ ⟨r⟩` -/
theorem mem_normalizer_zpowers {G : Type*} [Group G] [Finite G] {g r : G}
    (h : g * r * g⁻¹ ∈ zpowers r) : g ∈ normalizer (zpowers r : Set G) := by
  have hle : (zpowers r).map (MulAut.conj g).toMonoidHom ≤ zpowers r := by
    rintro _ ⟨x, ⟨n, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 h
    refine ⟨j * n, ?_⟩
    show r ^ (j * n) = g * r ^ n * g⁻¹
    rw [zpow_mul, hj, conj_zpow]
  have hcard : Nat.card (zpowers r) ≤ Nat.card ((zpowers r).map (MulAut.conj g).toMonoidHom) := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← heq]; exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = x := (MulAut.conj g).injective hyx
    rw [← this]; exact hy

theorem exists_nonconj_pow {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 90745943887872000)
    (r : G) (hr : orderOf r = 39)
    (hC13 : ∀ z : G, orderOf z = 13 → Nat.card (centralizer ({z} : Set G)) ≤ 39) :
    ∃ s : G, orderOf s = 39 ∧ ¬ IsConj r s := by
  classical
  have hv : orderOf (r ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hr]; norm_num
  have hN := (sylow13_data hG (r ^ 3) hv (hC13 _ hv)).2
  set R : Subgroup G := zpowers r with hR
  set M : Subgroup G := normalizer (R : Set G) with hM
  have hconj_mem : ∀ g ∈ M, ∃ j : ℤ, g * r * g⁻¹ = r ^ j := fun g hg => by
    have := (mem_normalizer_iff.1 hg r).1 (mem_zpowers r)
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 this
    exact ⟨j, hj.symm⟩
  have hMN : M ≤ normalizer (zpowers (r ^ 3) : Set G) := fun g hg => by
    apply mem_normalizer_zpowers
    obtain ⟨j, hj⟩ := hconj_mem g hg
    refine ⟨j, ?_⟩
    show (r ^ 3) ^ j = g * r ^ 3 * g⁻¹
    rw [← conj_pow, hj]
    simp only [← zpow_natCast, ← zpow_mul]
    rw [mul_comm]
  have hRM : R ≤ M := Subgroup.le_normalizer
  let φ := normalizerMonoidHom R
  have hRcard : Nat.card R = 39 := by rw [hR, Nat.card_zpowers, hr]
  have hZker : R.subgroupOf M ≤ φ.ker := by
    rintro ⟨g, hg⟩ hgR
    rw [MonoidHom.mem_ker]
    ext p
    obtain ⟨a, ha⟩ := mem_zpowers_iff.1 (show g ∈ R from hgR)
    obtain ⟨b, hb⟩ := mem_zpowers_iff.1 p.2
    show g * (p : G) * g⁻¹ = p
    rw [← ha, ← hb, (Commute.zpow_zpow_self r a b).eq]
    group
  have hker39 : 39 ≤ Nat.card φ.ker := by
    have h1 : Nat.card (R.subgroupOf M) ≤ Nat.card φ.ker := Subgroup.card_le_of_le hZker
    have h2 : Nat.card (R.subgroupOf M) = Nat.card R := Nat.card_congr (subgroupOfEquivOfLe hRM).toEquiv
    omega
  have e1 : Nat.card M = Nat.card (M ⧸ φ.ker) * Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have e2 : Nat.card (M ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hMle : Nat.card M ≤ 468 := hN ▸ Subgroup.card_le_of_le hMN
  have hrange : Nat.card φ.range ≤ 12 := by
    rw [e2] at e1
    by_contra hcon
    push Not at hcon
    nlinarith
  have hAut : Nat.card (MulAut R) = 24 := by
    haveI : IsCyclic R := isCyclic_zpowers r
    rw [IsCyclic.card_mulAut, hRcard,
      show (39 : ℕ) = 3 * 13 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  obtain ⟨α, hα⟩ : ∃ α : MulAut R, α ∉ φ.range := by
    by_contra hcon
    push Not at hcon
    have htop : φ.range = ⊤ := eq_top_iff.2 fun x _ => hcon x
    rw [htop, Subgroup.card_top, hAut] at hrange
    omega
  obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (α ⟨r, mem_zpowers r⟩).2
  have hord : orderOf (r ^ j) = 39 := by
    have h1 : orderOf ((α ⟨r, mem_zpowers r⟩ : R) : G) = 39 := by
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
      rw [Subgroup.orderOf_mk]; exact hr
    rw [hj]; exact h1
  refine ⟨r ^ j, hord, ?_⟩
  rintro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  have hcM : c ∈ M := by
    apply mem_normalizer_zpowers
    rw [hc]; exact mem_zpowers_iff.2 ⟨j, rfl⟩
  apply hα
  refine ⟨⟨c, hcM⟩, ?_⟩
  ext p
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 p.2
  have hp : p = (⟨r, mem_zpowers r⟩ : R) ^ n := by ext; simpa using hn.symm
  show c * (p : G) * c⁻¹ = (α p : G)
  rw [hp, map_zpow]
  simp only [Subgroup.coe_zpow]
  rw [← conj_zpow, hc, ← hj]

end CFSG.LeanEval.Ore.ThD
