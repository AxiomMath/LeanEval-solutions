module

public import LeanEval.Ore.Sporadic.McL9.Main
public import LeanEval.Ore.Sporadic.LyR3.W33S3

/-!
# Ly, order 9: the inverting element `b` for elements of order 9 of `C(z)`

Generic part.  `z` of order 3 in `G`, inverted by `s`, `M = C(z)` perfect with `M/⟨z⟩ ≅ McL`, and order-3
elements of `M/⟨z⟩` lifting (up to conjugacy) to elements of order 3 of `M`.  Then every `g ∈ M` of order 9
has `b` with `b z b⁻¹ = z⁻¹` and `b g b⁻¹ = g^2 z^j`.

Idea: conjugation by `s` induces an outer automorphism `φ` of `M/⟨z⟩` (`M` is perfect, so an inner `φ` would
give an element inverting `z` and acting trivially on `M/⟨z⟩`; that acts on `M` by a homomorphism to `⟨z⟩`,
which is trivial), and outer automorphisms of `McL` map elements of order 9 to conjugates of their squares
(`McL9.mcl_outer_fuses9`).
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.LyR3.W33

open scoped commutatorElement

open Subgroup CFSG.Sporadic.Recognition.LyonsSims CFSG.ComponentClassification.OuterAutomorphisms

theorem mem_normX_of_inv {G : Type*} [Group G] {z s : G} (hs : s * z * s⁻¹ = z⁻¹) : s ∈ NormX z := by
  have hs' : s⁻¹ * z * s = z⁻¹ := by
    have h1 : z = s⁻¹ * z⁻¹ * s := by
      calc z = s⁻¹ * (s * z * s⁻¹) * s := by group
        _ = s⁻¹ * z⁻¹ * s := by rw [hs]
    calc s⁻¹ * z * s = (s⁻¹ * z⁻¹ * s)⁻¹ := by group
      _ = z⁻¹ := by rw [← h1]
  rw [mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    exact mem_zpowers_iff.2 ⟨-k, by rw [← conj_zpow, hs, inv_zpow, zpow_neg]⟩
  · intro hh
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hh
    refine mem_zpowers_iff.2 ⟨-k, ?_⟩
    have : h = s⁻¹ * (s * h * s⁻¹) * s := by group
    have hc := conj_zpow (a := s⁻¹) (b := z) (i := k)
    simp only [inv_inv] at hc
    rw [this, ← hk, ← hc, hs', inv_zpow, zpow_neg]

theorem comm_twist {G : Type*} [Group G] (a b c d : G) (hca : c * a = a * c) (hcb : c * b = b * c)
    (hcd : c * d = d * c) (hda : d * a = a * d) (hdb : d * b = b * d) :
    ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
  have h1 : c * (b * d) * c⁻¹ = b * d := by
    rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, hcb, mul_assoc, hcd, mul_assoc]
  have h2 : d * a⁻¹ * d⁻¹ = a⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul]
    have : a⁻¹ * d = d * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hda, mul_assoc, mul_inv_cancel, mul_one]
    rw [← this]
  simp only [commutatorElement_def, mul_inv_rev]
  calc a * c * (b * d) * (c⁻¹ * a⁻¹) * (d⁻¹ * b⁻¹)
      = a * (c * (b * d) * c⁻¹) * a⁻¹ * d⁻¹ * b⁻¹ := by group
    _ = a * (b * d) * a⁻¹ * d⁻¹ * b⁻¹ := by rw [h1]
    _ = a * b * (d * a⁻¹ * d⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h2]


/-- conjugation by `s` induces an outer automorphism of `C(z)/⟨z⟩` when `C(z)` is perfect -/
theorem normQuotAut_not_inner {G : Type} [Group G] {z s : G} (hz : orderOf z = 3)
    (hs : s * z * s⁻¹ = z⁻¹) (hperf : Group.IsPerfect ↥(centralizer ({z} : Set G))) :
    (normQuotAut (X := z) (⟨s, mem_normX_of_inv hs⟩ : ↥(NormX z))) ∉ inner (CentQuot z) := by
  rintro ⟨q, hq⟩
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hzm : ∀ y : ↥(centralizer ({z} : Set G)), (y : G) * z = z * y := fun y =>
    mem_centralizer_singleton_iff.1 y.2
  -- the twisted action
  have hact : ∀ m' : ↥(centralizer ({z} : Set G)), ∃ k : ℤ,
      (m : G)⁻¹ * s * (m' : G) * ((m : G)⁻¹ * s)⁻¹ = (m' : G) * z ^ k := by
    intro m'
    have h1 := congrArg (fun φ => φ (QuotientGroup.mk m')) hq
    simp only [MulAut.conj_apply, normQuotAut_mk] at h1
    have h2 : (QuotientGroup.mk (m * m' * m⁻¹) : CentQuot z) =
        QuotientGroup.mk (conjCent (X := z) ⟨s, mem_normX_of_inv hs⟩ m') := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact h1
    rw [QuotientGroup.eq] at h2
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h2
    refine ⟨k, ?_⟩
    have hk'' : z ^ k = ((m : G) * m' * (m : G)⁻¹)⁻¹ * (s * (m' : G) * s⁻¹) := by
      have := congrArg Subtype.val hk
      simpa [conjCent_apply] using this
    have e3 : s * (m' : G) * s⁻¹ = (m : G) * m' * (m : G)⁻¹ * z ^ k := by
      rw [hk'']; group
    have hmz : (m : G)⁻¹ * z ^ k * (m : G) = z ^ k := by
      have h1 : (m : G) * z ^ k = z ^ k * m :=
        (Commute.zpow_right (show Commute (m : G) z from hzm m) k).eq
      rw [mul_assoc, ← h1]; group
    calc (m : G)⁻¹ * s * (m' : G) * ((m : G)⁻¹ * s)⁻¹ = (m : G)⁻¹ * (s * (m' : G) * s⁻¹) * m := by group
      _ = (m : G)⁻¹ * ((m : G) * m' * (m : G)⁻¹ * z ^ k) * m := by rw [e3]
      _ = (m' : G) * ((m : G)⁻¹ * z ^ k * (m : G)) := by group
      _ = (m' : G) * z ^ k := by rw [hmz]
  set u : G := (m : G)⁻¹ * s with hu
  have hmz' : (m : G)⁻¹ * z * m = z := by
    rw [mul_assoc, ← hzm m]; group
  have huz : u * z * u⁻¹ = z⁻¹ := by
    calc u * z * u⁻¹ = (m : G)⁻¹ * (s * z * s⁻¹) * m := by rw [hu]; group
      _ = (m : G)⁻¹ * z⁻¹ * m := by rw [hs]
      _ = ((m : G)⁻¹ * z * m)⁻¹ := by group
      _ = z⁻¹ := by rw [hmz']
  have hcz : ∀ (y : ↥(centralizer ({z} : Set G))) (i : ℤ), z ^ i * (y : G) = (y : G) * z ^ i := fun y i =>
    (Commute.zpow_right (show Commute (y : G) z from hzm y) i).eq.symm
  let C : Subgroup ↥(centralizer ({z} : Set G)) :=
    { carrier := {y | u * (y : G) * u⁻¹ = y}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Subgroup.coe_mul] at ha hb ⊢
        calc u * ((a : G) * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by group
          _ = a * b := by rw [ha, hb]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq, Subgroup.coe_inv] at ha ⊢
        calc u * (a : G)⁻¹ * u⁻¹ = (u * a * u⁻¹)⁻¹ := by group
          _ = (a : G)⁻¹ := by rw [ha] }
  have hle : commutator ↥(centralizer ({z} : Set G)) ≤ C := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    show u * ((⁅a, b⁆ : ↥(centralizer ({z} : Set G))) : G) * u⁻¹ = ((⁅a, b⁆ : ↥(centralizer ({z} : Set G))) : G)
    obtain ⟨i, hi⟩ := hact a
    obtain ⟨j, hj⟩ := hact b
    have e1 : u * (((⁅a, b⁆ : ↥(centralizer ({z} : Set G))) : G)) * u⁻¹ =
        ⁅u * (a : G) * u⁻¹, u * (b : G) * u⁻¹⁆ := by
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have e2 : (((⁅a, b⁆ : ↥(centralizer ({z} : Set G))) : G)) = ⁅(a : G), (b : G)⁆ := by
      simp [commutatorElement_def]
    rw [e1, e2]
    have hu1 : u * (a : G) * u⁻¹ = a * z ^ i := by rw [hu]; exact hi
    have hu2 : u * (b : G) * u⁻¹ = b * z ^ j := by rw [hu]; exact hj
    rw [hu1, hu2]
    exact comm_twist (a : G) (b : G) (z ^ i) (z ^ j) (hcz a i) (hcz b i)
      (Commute.zpow_zpow_self z i j).eq (hcz a j) (hcz b j)
  obtain ⟨hperf'⟩ := hperf
  have htop : C = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : Subgroup ↥(centralizer ({z} : Set G))) = commutator ↥(centralizer ({z} : Set G)) := hperf'.symm
      _ ≤ C := hle
  have hzC : (⟨z, self_mem_centralizer_singleton z⟩ : ↥(centralizer ({z} : Set G))) ∈ C := by
    rw [htop]; trivial
  have hzz : u * z * u⁻¹ = z := hzC
  rw [huz] at hzz
  have hz3' : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hz1 : z = 1 := by
    have h2 : z * z = 1 := by
      have := mul_inv_cancel z
      rwa [hzz] at this
    have : z = z ^ 3 * (z * z)⁻¹ := by group
    rw [this, hz3', h2]; group
  rw [hz1, orderOf_one] at hz
  omega


open CFSG.Blueprint.NativeSporadic in
/-- **order 9 in `C(z)`**: for `g ∈ C(z)` of order 9 there is `b` inverting `z` with `b g b⁻¹ = g ^ 2 * z ^ j`. -/
theorem exists_b_ord9 {G : Type} [Group G] {z s : G} (hz : orderOf z = 3) (hs : s * z * s⁻¹ = z⁻¹)
    (hperf : Group.IsPerfect ↥(centralizer ({z} : Set G))) (e : CentQuot z ≃* Carrier .McL)
    (hlift : ∀ u : CentQuot z, orderOf u = 3 → ∃ w : ↥(centralizer ({z} : Set G)),
      orderOf w = 3 ∧ IsConj (QuotientGroup.mk w : CentQuot z) u)
    {g : G} (hgM : g ∈ centralizer ({z} : Set G)) (hg9 : orderOf g = 9) :
    ∃ b : G, ∃ κ j : ℕ, κ % 3 = 2 ∧ b * z * b⁻¹ = z⁻¹ ∧ b * g * b⁻¹ = g ^ κ * z ^ j := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz3 : z ^ 3 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have hzm : ∀ y : ↥(centralizer ({z} : Set G)), (y : G) * z = z * y := fun y =>
    mem_centralizer_singleton_iff.1 y.2
  set zc : ↥(centralizer ({z} : Set G)) := ⟨z, self_mem_centralizer_singleton z⟩ with hzc
  set gM : ↥(centralizer ({z} : Set G)) := ⟨g, hgM⟩ with hgMdef
  have hg9' : g ^ 9 = 1 := by rw [← hg9]; exact pow_orderOf_eq_one g
  -- the class of `g` has order 9 in `M/⟨z⟩`
  have hx9 : orderOf (QuotientGroup.mk gM : CentQuot z) = 9 := by
    have h9 : (QuotientGroup.mk gM : CentQuot z) ^ (3 ^ 2) = 1 := by
      rw [← QuotientGroup.mk_pow]
      have : gM ^ (3 ^ 2) = 1 := Subtype.ext (by simpa [hgMdef] using hg9')
      rw [this]; rfl
    have h3 : ¬ (QuotientGroup.mk gM : CentQuot z) ^ (3 ^ 1) = 1 := by
      intro h
      have h' : (QuotientGroup.mk gM : CentQuot z) ^ 3 = 1 := by simpa using h
      have hcube := cube_one_of_quot zc (fun m => Subtype.ext (hzm m))
        (Subtype.ext (by simpa [hzc] using hz3)) hlift h'
      have : g ^ 3 = 1 := by simpa [hgMdef] using congrArg Subtype.val hcube
      have := orderOf_dvd_of_pow_eq_one this
      rw [hg9] at this
      omega
    simpa using orderOf_eq_prime_pow h3 h9
  -- the outer automorphism induced by `s`
  have hout := normQuotAut_not_inner hz hs hperf
  have hfuse := McL9.mcl_outer_fuses9 e _ hout _ hx9
  obtain ⟨cb, hcb⟩ := isConj_iff.1 hfuse
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective cb
  have h2 : (QuotientGroup.mk (m * conjCent (X := z) ⟨s, mem_normX_of_inv hs⟩ gM * m⁻¹) :
      CentQuot z) = QuotientGroup.mk (gM ^ 2) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    have := hcb
    rw [normQuotAut_mk] at this
    exact this
  rw [QuotientGroup.eq] at h2
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h2
  have hk' : z ^ k = ((m : G) * (s * g * s⁻¹) * (m : G)⁻¹)⁻¹ * g ^ 2 := congrArg Subtype.val hk
  have hmz : (m : G) * z⁻¹ * (m : G)⁻¹ = z⁻¹ := by
    have hc : Commute (m : G) z⁻¹ := (show Commute (m : G) z from hzm m).inv_right
    rw [hc.eq]; group
  have hA : (m : G) * (s * g * s⁻¹) * (m : G)⁻¹ = g ^ 2 * (z ^ k)⁻¹ := by
    rw [hk']; group
  have hzk : (z ^ k)⁻¹ = z ^ ((-k) % 3).toNat := by
    have h3 : z ^ (3 : ℤ) = 1 := by simpa using hz3
    have h0 : 0 ≤ (-k) % (3 : ℤ) := Int.emod_nonneg _ (by norm_num)
    rw [← zpow_neg, zpow_eq_zpow_emod (-k) h3, ← zpow_natCast, Int.toNat_of_nonneg h0]
  refine ⟨(m : G) * s, 2, ((-k) % 3).toNat, by norm_num, ?_, ?_⟩
  · calc (m : G) * s * z * ((m : G) * s)⁻¹ = (m : G) * (s * z * s⁻¹) * (m : G)⁻¹ := by group
      _ = z⁻¹ := by rw [hs, hmz]
  · calc (m : G) * s * g * ((m : G) * s)⁻¹ = (m : G) * (s * g * s⁻¹) * (m : G)⁻¹ := by group
      _ = g ^ 2 * (z ^ k)⁻¹ := hA
      _ = g ^ 2 * z ^ ((-k) % 3).toNat := by rw [hzk]

end CFSG.LeanEval.Ore.LyR3.W33
