module

public import LeanEval.Ore.Sporadic.J4.P5.Gen5A
public import LeanEval.Ore.Sporadic.J4.P11A.Q8

/-!
# Generic `p = 11` (class 11A): `g ∈ C(t)` with `|C(t)| = 31944 = 2³·3·11³` and a quaternion Sylow 2-subgroup
-/

public section

namespace CFSG.LeanEval.Ore.J4P11A

open Subgroup CFSG.LeanEval.Ore CFSG.LeanEval.Ore.J4P5

variable {G : Type*} [Group G] [Finite G]

theorem decomp11 {t g : G} (ht : orderOf t = 11) (htg : t ∈ zpowers g) (hN : orderOf g ∣ 88) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 10 ∧ ∃ h : G, h ^ 8 = 1 ∧ h * t = t * h ∧ g = t ^ a * h := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set N := orderOf g with hNdef
  have h11N : 11 ∣ N := ht ▸ orderOf_dvd_of_mem_zpowers htg
  have hg : g ^ 88 = 1 := orderOf_dvd_iff_pow_eq_one.1 hN
  set x := g ^ 56 with hx
  set h := g ^ 33 with hh
  have hgx : g = x * h := by
    rw [hx, hh, ← pow_add, show 56 + 33 = 88 + 1 by norm_num, pow_succ, hg, one_mul]
  have hx11 : x ^ 11 = 1 := by
    rw [hx, ← pow_mul, show 56 * 11 = 88 * 7 by norm_num, pow_mul, hg, one_pow]
  have hx1 : x ≠ 1 := by
    intro h1
    have : N ∣ 56 := orderOf_dvd_of_pow_eq_one h1
    have := h11N.trans this
    omega
  have hxo : orderOf x = 11 := orderOf_eq_prime hx11 hx1
  have h8 : h ^ 8 = 1 := by
    rw [hh, ← pow_mul, show 33 * 8 = 88 * 3 by norm_num, pow_mul, hg, one_pow]
  obtain ⟨e, he⟩ := mem_zpowers_iff.1 htg
  have hcomm : h * t = t * h := by
    rw [← he, hh]
    exact (((Commute.refl g).zpow_right e).pow_left 33).eq
  have hxA : x ∈ zpowers g := ⟨56, by simp [hx]⟩
  have hxt : x ∈ zpowers t := by
    set A := zpowers g with hA
    have hxle : zpowers x ≤ A := (zpowers_le).2 hxA
    have htle : zpowers t ≤ A := (zpowers_le).2 htg
    have hc1 : Nat.card ((zpowers x).subgroupOf A) = 11 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hxle).toEquiv, Nat.card_zpowers, hxo]
    have hc2 : Nat.card ((zpowers t).subgroupOf A) = 11 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe htle).toEquiv, Nat.card_zpowers, ht]
    have heq : (zpowers x).subgroupOf A = (zpowers t).subgroupOf A :=
      (IsCyclic.subgroup_eq_iff_card_eq).2 (hc1.trans hc2.symm)
    have : (⟨x, hxA⟩ : A) ∈ (zpowers x).subgroupOf A := mem_zpowers x
    rw [heq] at this
    exact this
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hxt
  have hkmod : t ^ (k % 11) = x := by
    have := zpow_mod_orderOf t k
    rw [ht] at this
    rw [← hk]; exact_mod_cast this
  have hk0 : k % 11 ≠ 0 := by
    intro h0
    rw [h0, zpow_zero] at hkmod
    exact hx1 hkmod.symm
  have hk5 : k % 11 < 11 := Int.emod_lt_of_pos _ (by norm_num)
  have hknn : 0 ≤ k % 11 := Int.emod_nonneg _ (by norm_num)
  refine ⟨(k % 11).toNat, by omega, by omega, h, h8, hcomm, ?_⟩
  rw [hgx]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg hknn, hkmod]

theorem conj_iter11 {n t : G} (hn : n * t * n⁻¹ = t ^ 2) (j : ℕ) :
    n ^ j * t * (n ^ j)⁻¹ = t ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : n ^ (j + 1) * t * (n ^ (j + 1))⁻¹ = n * (n ^ j * t * (n ^ j)⁻¹) * n⁻¹ := by
      rw [pow_succ']; group
    rw [this, ih]
    have h0 : (n * t * n⁻¹) ^ (2 ^ j) = n * t ^ (2 ^ j) * n⁻¹ := conj_pow
    rw [← h0, hn, ← pow_mul, pow_succ]; ring_nf

theorem reduce11 {n t : G} (ht11 : t ^ 11 = 1) (hn : n * t * n⁻¹ = t ^ 2) {a : ℕ} (ha : 1 ≤ a)
    (ha10 : a ≤ 10) : ∃ c : G, c⁻¹ * t ^ a * c = t := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 10, a * 2 ^ (j : ℕ) % 11 = 1 := by
    have : ∀ a : Fin 11, a.val ≠ 0 → ∃ j : Fin 10, a.val * 2 ^ (j : ℕ) % 11 = 1 := by decide
    exact this ⟨a, by omega⟩ (by simp; omega)
  refine ⟨(n ^ (j : ℕ))⁻¹, ?_⟩
  have h1 : n ^ (j : ℕ) * t ^ a * (n ^ (j : ℕ))⁻¹ = t ^ (2 ^ (j : ℕ) * a) := by
    have : n ^ (j : ℕ) * t ^ a * (n ^ (j : ℕ))⁻¹ = (n ^ (j : ℕ) * t * (n ^ (j : ℕ))⁻¹) ^ a := conj_pow.symm
    rw [this, conj_iter11 hn, ← pow_mul]
  have h2 : t ^ (2 ^ (j : ℕ) * a) = t := by
    have hm : (2 ^ (j : ℕ) * a) % 11 = 1 := by rw [mul_comm]; exact hj
    conv_lhs => rw [← Nat.div_add_mod (2 ^ (j : ℕ) * a) 11, pow_add, pow_mul, ht11, one_pow, one_mul, hm,
      pow_one]
  simpa [h1] using h2

theorem conj_cent11 {t u g : G} (hu : u * t = t * u) :
    t * (u * g * u⁻¹) = u * (t * g) * u⁻¹ := by
  calc t * (u * g * u⁻¹) = (t * u) * g * u⁻¹ := by group
    _ = u * t * g * u⁻¹ := by rw [← hu]
    _ = u * (t * g) * u⁻¹ := by group

theorem dvd88 {N : ℕ} (hdvd : N ∣ 31944) (h3 : ¬ 3 ∣ N) (h121 : ¬ 121 ∣ N) : N ∣ 88 := by
  have hcop : Nat.Coprime N 3 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h3)
  have h1 : N ∣ 10648 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
  have key : ∀ N ∈ Nat.divisors 10648, ¬ 121 ∣ N → N ∣ 88 := by decide +kernel
  exact key N (Nat.mem_divisors.2 ⟨h1, by norm_num⟩) h121

/-- hypotheses -/
structure Data11 (t n i j : G) : Prop where
  ht : orderOf t = 11
  hn : n * t * n⁻¹ = t ^ 2
  hC : Nat.card (centralizer ({t} : Set G)) = 31944
  hi : i * t = t * i
  hj : j * t = t * j
  hi4 : i ^ 4 = 1
  hj2 : j ^ 2 = i ^ 2
  hji : j * i * j⁻¹ = i⁻¹
  hi2 : i ^ 2 ≠ 1
  hU : ∀ a b : ℕ, a < 4 → b < 2 → ∃ u : G, u * t = t * u ∧ ∃ r ∈ ({1, i ^ 2, i} : Set G),
    u * r * u⁻¹ = i ^ a * j ^ b
  hR : ∀ r ∈ ({1, i ^ 2, i} : Set G), t * r ∈ commutatorSet G
  h121 : ∀ g : G, orderOf g ≠ 121

variable {t n i j : G} (D : Data11 t n i j)
include D

theorem core11 {h : G} (hh : h ∈ centralizer ({t} : Set G)) (h8 : h ^ 8 = 1) :
    t * h ∈ commutatorSet G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card (centralizer ({t} : Set G))).factorization 2 = 3 := by
    rw [D.hC, Nat.factorization_def _ Nat.prime_two]
    have : padicValNat 2 31944 = 3 := by decide +kernel
    exact this
  have hiC : i ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 D.hi
  have hjC : j ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 D.hj
  have hRC : closure ({i, j} : Set G) ≤ centralizer ({t} : Set G) := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact hiC
    · exact hjC
  obtain ⟨x, hx, hxR⟩ := sylow_conj_gen (p := 2) (k := 3) hRC
    (by rw [q8_card D.hi4 D.hj2 D.hji D.hi2]; norm_num) hfac hh (by simpa using h8)
  obtain ⟨a, b, ha, hb, hab⟩ := q8_mem D.hi4 D.hj2 D.hji hxR
  obtain ⟨u, hu, r, hr, hur⟩ := D.hU a b ha hb
  have hxt : x * t = t * x := mem_centralizer_singleton_iff.1 hx
  have hv : (x⁻¹ * u) * t = t * (x⁻¹ * u) := by
    have h1 : x⁻¹ * t = t * x⁻¹ := by
      calc x⁻¹ * t = x⁻¹ * (t * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * t) * x⁻¹ := by rw [hxt]
        _ = t * x⁻¹ := by group
    calc (x⁻¹ * u) * t = x⁻¹ * (u * t) := by group
      _ = x⁻¹ * (t * u) := by rw [hu]
      _ = (x⁻¹ * t) * u := by group
      _ = (t * x⁻¹) * u := by rw [h1]
      _ = t * (x⁻¹ * u) := by group
  have e : h = (x⁻¹ * u) * r * (x⁻¹ * u)⁻¹ := by
    have : h = x⁻¹ * (x * h * x⁻¹) * x := by group
    rw [this, hab, ← hur]; group
  rw [e, conj_cent11 hv]
  exact conj_mem_commutatorSet (D.hR r hr) _

/-- **the covering inside `C(t)` for `p = 11`** -/
theorem cover11 : ∀ g ∈ centralizer ({t} : Set G), t ∈ zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 11 → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  intro g hg htg hodd
  have hdvd : orderOf g ∣ 31944 := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({t} : Set G)) hg
    rwa [D.hC] at this
  have h3 : ¬ 3 ∣ orderOf g := hodd 3 (by norm_num) (by norm_num) (by norm_num)
  have h121 : ¬ 121 ∣ orderOf g := by
    intro hd
    have hpos : orderOf g ≠ 0 := (orderOf_pos g).ne'
    exact D.h121 _ (by rw [orderOf_pow_orderOf_div hpos hd])
  have h88 : orderOf g ∣ 88 := dvd88 hdvd h3 h121
  obtain ⟨a, ha1, ha10, h, h8, hht, hgh⟩ := decomp11 D.ht htg h88
  have ht11 : t ^ 11 = 1 := by rw [← D.ht]; exact pow_orderOf_eq_one t
  obtain ⟨c, hc⟩ := reduce11 ht11 D.hn ha1 ha10
  have hta : h * t ^ a = t ^ a * h := (Commute.pow_right (show Commute h t from hht) a).eq
  set h' := c⁻¹ * h * c with hh'
  have h'C : h' ∈ centralizer ({t} : Set G) := by
    rw [mem_centralizer_singleton_iff]
    show h' * t = t * h'
    have : t = c⁻¹ * t ^ a * c := hc.symm
    calc h' * t = c⁻¹ * h * c * (c⁻¹ * t ^ a * c) := by rw [← this]
      _ = c⁻¹ * (h * t ^ a) * c := by group
      _ = c⁻¹ * (t ^ a * h) * c := by rw [hta]
      _ = (c⁻¹ * t ^ a * c) * (c⁻¹ * h * c) := by group
      _ = t * h' := by rw [hc]
  have h'8 : h' ^ 8 = 1 := by
    have : h' ^ 8 = c⁻¹ * h ^ 8 * c := by
      have h0 : (c⁻¹ * h * c⁻¹⁻¹) ^ 8 = c⁻¹ * h ^ 8 * c⁻¹⁻¹ := conj_pow
      simpa using h0
    rw [this, h8]; group
  have hcore := core11 D h'C h'8
  have e : g = c * (t * h') * c⁻¹ := by
    have : t * h' = (c⁻¹ * t ^ a * c) * (c⁻¹ * h * c) := by rw [hc]
    rw [this, hgh]; group
  rw [e]
  exact conj_mem_commutatorSet hcore c

end CFSG.LeanEval.Ore.J4P11A
