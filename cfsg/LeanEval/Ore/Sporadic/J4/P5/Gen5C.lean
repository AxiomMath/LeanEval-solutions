module

public import LeanEval.Ore.Sporadic.J4.P5.Gen5B

/-!
# Generic `p = 5`: the class lemmas and the final assembly

`G` finite, `t ∈ G` of order `5` with `|C(t)| = 6720`.  Hypotheses (all kernel-checked for J4):
a Sylow `2`-subgroup `S` of `C(t)` (order `64`) each of whose elements is `C(t)`-conjugate to one
of finitely many representatives `r` with `t * r` a commutator; an element `x7` of order `7` with
`t * x7`, `t * x7⁻¹` commutators, an element `m` of order `3` with `m x7 m⁻¹ = x7²`, and nine
Sylow `7`-subgroups.
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open Subgroup CFSG.LeanEval.Ore

variable {G : Type*} [Group G] [Finite G]

section core

variable {t n x7 m : G} {S : Subgroup G} {R : Set G} {c : Fin 9 → G}

/-- all hypotheses of the core argument, bundled -/
structure Data5 (t n x7 m : G) (S : Subgroup G) (R : Set G) (c : Fin 9 → G) : Prop where
  ht5 : orderOf t = 5
  hC : Nat.card (centralizer ({t} : Set G)) = 6720
  hn : n⁻¹ * t * n = t ^ 2
  hSC : S ≤ centralizer ({t} : Set G)
  hS : Nat.card S = 64
  hR : ∀ r ∈ R, t * r ∈ commutatorSet G
  hSrep : ∀ s ∈ S, ∃ u ∈ centralizer ({t} : Set G), ∃ r ∈ R, u * r * u⁻¹ = s
  hx : x7 ∈ centralizer ({t} : Set G)
  hx7 : x7 ^ 7 = 1
  hx1 : x7 ≠ 1
  hm : m ∈ centralizer ({t} : Set G)
  hm3 : m ^ 3 = 1
  hmx : m * x7 * m⁻¹ = x7 ^ 2
  hw1 : t * x7 ∈ commutatorSet G
  hw2 : t * x7⁻¹ ∈ commutatorSet G
  hc : ∀ i, c i ∈ centralizer ({t} : Set G)
  hdist : ∀ i j : Fin 9, i < j → ∀ k : ℕ, k < 7 →
    c i * x7 * (c i)⁻¹ ≠ (c j * x7 * (c j)⁻¹) ^ k

theorem commute_of_mem {u : G} (hu : u ∈ centralizer ({t} : Set G)) :
    u * t = t * u := mem_centralizer_singleton_iff.1 hu

theorem conj_cent {u : G} (hu : u ∈ centralizer ({t} : Set G)) (g : G) :
    t * (u * g * u⁻¹) = u * (t * g) * u⁻¹ := by
  have h := commute_of_mem (t := t) hu
  calc t * (u * g * u⁻¹) = (t * u) * g * u⁻¹ := by group
    _ = u * t * g * u⁻¹ := by rw [← h]
    _ = u * (t * g) * u⁻¹ := by group

variable (D : Data5 t n x7 m S R c)
include D

theorem two_part {h : G} (hh : h ∈ centralizer ({t} : Set G)) (h64 : h ^ 64 = 1) :
    t * h ∈ commutatorSet G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card (centralizer ({t} : Set G))).factorization 2 = 6 := by
    rw [D.hC, Nat.factorization_def _ Nat.prime_two]
    have : padicValNat 2 6720 = 6 := by decide +kernel
    exact this
  obtain ⟨x, hx, hxS⟩ := sylow_conj_gen (p := 2) (k := 6) D.hSC (by rw [D.hS]; norm_num) hfac hh
    (by simpa using h64)
  obtain ⟨u, hu, r, hr, hur⟩ := D.hSrep _ hxS
  have hv : x⁻¹ * u ∈ centralizer ({t} : Set G) := mul_mem (inv_mem hx) hu
  have e : h = (x⁻¹ * u) * r * (x⁻¹ * u)⁻¹ := by
    have : h = x⁻¹ * (x * h * x⁻¹) * x := by group
    rw [this, ← hur]; group
  rw [e, conj_cent hv]
  exact conj_mem_commutatorSet (D.hR r hr) _

theorem seven_conj {w : G} (hw : w ∈ centralizer ({t} : Set G)) (hw7 : w ^ 7 = 1) :
    ∃ y ∈ centralizer ({t} : Set G), ∃ j : ℕ, y * w * y⁻¹ = x7 ^ j := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfac : (Nat.card (centralizer ({t} : Set G))).factorization 7 = 1 := by
    rw [D.hC, Nat.factorization_def _ (by norm_num : Nat.Prime 7)]
    have : padicValNat 7 6720 = 1 := by decide +kernel
    exact this
  have hxo : orderOf x7 = 7 := orderOf_eq_prime D.hx7 D.hx1
  have hRC : zpowers x7 ≤ centralizer ({t} : Set G) := (zpowers_le).2 D.hx
  obtain ⟨y, hy, hyR⟩ := sylow_conj_gen (p := 7) (k := 1) hRC (by rw [Nat.card_zpowers, hxo]; simp)
    hfac hw (by simpa using hw7)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hyR
  refine ⟨y, hy, (k % 7).toNat, ?_⟩
  have h1 := zpow_mod_orderOf x7 k
  rw [hxo] at h1
  have h3 : 0 ≤ k % 7 := Int.emod_nonneg _ (by norm_num)
  rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg h3]
  exact_mod_cast h1.symm

theorem conj_step {a : ℕ} : m * (t * x7 ^ a) * m⁻¹ = t * x7 ^ (2 * a) := by
  have hmt : m * t = t * m := by
    have := commute_of_mem (t := t) D.hm; exact this
  have hx : m * x7 ^ a * m⁻¹ = x7 ^ (2 * a) := by
    rw [show m * x7 ^ a * m⁻¹ = (m * x7 * m⁻¹) ^ a from conj_pow.symm, D.hmx, ← pow_mul]
  calc m * (t * x7 ^ a) * m⁻¹ = (m * t) * x7 ^ a * m⁻¹ := by group
    _ = t * (m * x7 ^ a * m⁻¹) := by rw [hmt]; group
    _ = t * x7 ^ (2 * a) := by rw [hx]

theorem tx_pow (j : ℕ) (hj : j % 7 ≠ 0) : t * x7 ^ j ∈ commutatorSet G := by
  have red : ∀ j : ℕ, x7 ^ j = x7 ^ (j % 7) := fun j => by
    conv_lhs => rw [← Nat.div_add_mod j 7, pow_add, pow_mul, D.hx7, one_pow, one_mul]
  have key : ∀ a b : ℕ, t * x7 ^ a ∈ commutatorSet G → b % 7 = (2 * a) % 7 →
      t * x7 ^ b ∈ commutatorSet G := fun a b ha hb => by
    have := conj_mem_commutatorSet ha m
    rw [conj_step D] at this
    rw [red b, hb, ← red]; exact this
  have h6 : t * x7 ^ 6 ∈ commutatorSet G := by
    have : x7 ^ 6 = x7⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ]; exact D.hx7
    rw [this]; exact D.hw2
  have h1 : t * x7 ^ 1 ∈ commutatorSet G := by simpa using D.hw1
  have h2 := key 1 2 h1 (by norm_num)
  have h4 := key 2 4 h2 (by norm_num)
  have h5 := key 6 5 h6 (by norm_num)
  have h3 := key 5 3 h5 (by norm_num)
  rw [red j]
  have : j % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases hj7 : j % 7
  · exact absurd rfl hj
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem seven_part {w : G} (hw : w ∈ centralizer ({t} : Set G)) (hw7 : w ^ 7 = 1) (hw1 : w ≠ 1) :
    t * w ∈ commutatorSet G := by
  obtain ⟨y, hy, j, hj⟩ := seven_conj D hw hw7
  have hj0 : j % 7 ≠ 0 := by
    intro h0
    apply hw1
    have : x7 ^ j = 1 := by
      conv_lhs => rw [← Nat.div_add_mod j 7, pow_add, pow_mul, D.hx7, one_pow, one_mul, h0, pow_zero]
    rw [this] at hj
    have : y * w * y⁻¹ = 1 := hj
    calc w = y⁻¹ * (y * w * y⁻¹) * y := by group
      _ = 1 := by rw [this]; group
  have h := conj_mem_commutatorSet (tx_pow D j hj0) y⁻¹
  have e : t * w = y⁻¹ * (t * x7 ^ j) * y⁻¹⁻¹ := by
    have hw' : w = y⁻¹ * x7 ^ j * y⁻¹⁻¹ := by rw [← hj]; group
    rw [hw', conj_cent (inv_mem hy)]
  rw [e]; exact h

theorem comm_x7 {z : G} {j : ℕ} (hj : j % 7 ≠ 0) (hz : z * x7 ^ j = x7 ^ j * z) :
    z * x7 = x7 * z := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (j * k) % 7 = 1 := by
    have : j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h
    exacts [⟨1, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
      ⟨6, by omega⟩]
  have red : x7 ^ (j * k) = x7 := by
    conv_lhs => rw [← Nat.div_add_mod (j * k) 7, pow_add, pow_mul, D.hx7, one_pow, one_mul, hk, pow_one]
  have hc : Commute z (x7 ^ j) := hz
  have := (hc.pow_right k).eq
  rwa [← pow_mul, red] at this

theorem core {h : G} (hh : h ∈ centralizer ({t} : Set G)) (h448 : h ^ 448 = 1) :
    t * h ∈ commutatorSet G := by
  set h2 := h ^ 385 with hh2
  set h7 := h ^ 64 with hh7
  have hsplit : h = h2 * h7 := by
    rw [hh2, hh7, ← pow_add, show 385 + 64 = 448 + 1 by norm_num, pow_succ, h448, one_mul]
  have h2C : h2 ∈ centralizer ({t} : Set G) := pow_mem hh _
  have h7C : h7 ∈ centralizer ({t} : Set G) := pow_mem hh _
  have h2_64 : h2 ^ 64 = 1 := by
    rw [hh2, ← pow_mul, show 385 * 64 = 448 * 55 by norm_num, pow_mul, h448, one_pow]
  have h7_7 : h7 ^ 7 = 1 := by
    rw [hh7, ← pow_mul, show 64 * 7 = 448 by norm_num, h448]
  have hcomm : h2 * h7 = h7 * h2 := by
    rw [hh2, hh7, ← pow_add, ← pow_add, add_comm]
  by_cases hc7 : h7 = 1
  · have : h = h2 := by rw [hsplit, hc7, mul_one]
    rw [this]; exact two_part D h2C h2_64
  by_cases hc2 : h2 = 1
  · have : h = h7 := by rw [hsplit, hc2, one_mul]
    rw [this]; exact seven_part D h7C h7_7 hc7
  exfalso
  obtain ⟨y, hy, j, hj⟩ := seven_conj D h7C h7_7
  have hj0 : j % 7 ≠ 0 := by
    intro h0
    apply hc7
    have : x7 ^ j = 1 := by
      conv_lhs => rw [← Nat.div_add_mod j 7, pow_add, pow_mul, D.hx7, one_pow, one_mul, h0, pow_zero]
    rw [this] at hj
    calc h7 = y⁻¹ * (y * h7 * y⁻¹) * y := by group
      _ = 1 := by rw [show y * h7 * y⁻¹ = 1 from hj]; group
  have hzC : y * h2 * y⁻¹ ∈ centralizer ({t} : Set G) := mul_mem (mul_mem hy h2C) (inv_mem hy)
  have hz64 : (y * h2 * y⁻¹) ^ 64 = 1 := by
    rw [conj_pow, h2_64]; group
  have hzj : (y * h2 * y⁻¹) * x7 ^ j = x7 ^ j * (y * h2 * y⁻¹) := by
    rw [← hj]
    calc y * h2 * y⁻¹ * (y * h7 * y⁻¹) = y * (h2 * h7) * y⁻¹ := by group
      _ = y * (h7 * h2) * y⁻¹ := by rw [hcomm]
      _ = y * h7 * y⁻¹ * (y * h2 * y⁻¹) := by group
  have hzx := comm_x7 D hj0 hzj
  have htC : t ∈ centralizer ({t} : Set G) := mem_centralizer_singleton_iff.2 rfl
  have hone := odd7 (C := centralizer ({t} : Set G)) D.hC htC D.ht5 D.hx D.hx7 D.hx1
    (commute_of_mem D.hx).symm D.hm D.hm3 D.hmx c D.hc D.hdist hzC hz64 hzx
  apply hc2
  calc h2 = y⁻¹ * (y * h2 * y⁻¹) * y := by group
    _ = 1 := by rw [hone]; group

/-- **the final statement for `p = 5`** -/
theorem cent_comm_5 : ∀ g ∈ centralizer ({t} : Set G), t ∈ zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 5 → ¬ q ∣ orderOf g) → g ∈ commutatorSet G := by
  intro g hg htg hodd
  have hdvd : orderOf g ∣ 6720 := by
    have := Subgroup.orderOf_dvd_natCard (centralizer ({t} : Set G)) hg
    rwa [D.hC] at this
  have h3 : ¬ 3 ∣ orderOf g := hodd 3 (by norm_num) (by norm_num) (by norm_num)
  have h2240 : orderOf g ∣ 2240 := by
    have hcop : Nat.Coprime (orderOf g) 3 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h3)
    exact hcop.dvd_of_dvd_mul_right (by simpa using hdvd)
  obtain ⟨a, ha1, ha4, h, h448, hht, hgh⟩ := decomp5 D.ht5 htg h2240
  have ht5' : t ^ 5 = 1 := by rw [← D.ht5]; exact pow_orderOf_eq_one t
  obtain ⟨c, hc⟩ := reduce_a1 ht5' D.hn ha1 ha4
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
  have h'448 : h' ^ 448 = 1 := by
    have : h' ^ 448 = c⁻¹ * h ^ 448 * c := by
      have h0 : (c⁻¹ * h * c⁻¹⁻¹) ^ 448 = c⁻¹ * h ^ 448 * c⁻¹⁻¹ := conj_pow
      simpa using h0
    rw [this, h448]; group
  have hcore := core D h'C h'448
  have e : g = c * (t * h') * c⁻¹ := by
    have : t * h' = (c⁻¹ * t ^ a * c) * (c⁻¹ * h * c) := by rw [hc]
    rw [this, hgh]; group
  rw [e]
  exact conj_mem_commutatorSet hcore c

end core

end CFSG.LeanEval.Ore.J4P5
