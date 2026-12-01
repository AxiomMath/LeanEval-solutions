module

public import LeanEval.Ore.Sporadic.B.Primes.Generic
public import LeanEval.Ore.Sporadic.MFive.Cover
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Order-39 elements form one class, abstract group-theoretic core

Let `G` be finite with `13 ∥ |G|`, `t` of order 13 normalised by `x` (acting as `2`, a primitive
root), and `s₁ s₂ s₃` generating an `S₄` inside `C(t)` with `|C(t)| ≤ 312`.  Then any two elements of
order `39` are conjugate.
-/

public section

namespace CFSG.LeanEval.Ore.Cover39

open Subgroup

variable {G : Type*} [Group G]

theorem mem_cent_of_comm {t g : G} (h : t * g = g * t) : g ∈ centralizer ({t} : Set G) := by
  rw [mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact h

theorem comm_of_mem_cent {t g : G} (h : g ∈ centralizer ({t} : Set G)) : t * g = g * t := by
  rw [mem_centralizer_iff] at h; exact h t (Set.mem_singleton t)

/-- the relations for an `S₄ = ⟨s₁,s₂,s₃⟩` that centralises `t` -/
structure Data (t x s1 s2 s3 : G) : Prop where
  ht : orderOf t = 13
  hx : x * t * x⁻¹ = t ^ 2
  h1 : s1 * s1 = 1
  h2 : s2 * s2 = 1
  h3 : s3 * s3 = 1
  b12 : s1 * s2 * s1 = s2 * s1 * s2
  b23 : s2 * s3 * s2 = s3 * s2 * s3
  c13 : s1 * s3 = s3 * s1
  n13 : s1 * s3 ≠ 1
  t1 : t * s1 = s1 * t
  t2 : t * s2 = s2 * t
  t3 : t * s3 = s3 * t

namespace Data

variable {t x s1 s2 s3 : G} (D : Data t x s1 s2 s3)
include D

theorem s12_ne : s1 * s2 ≠ 1 := by
  intro h
  have e2 : s2 = s1 := by
    calc s2 = s1 * (s1 * s2) := by rw [← mul_assoc, D.h1, one_mul]
      _ = s1 := by rw [h, mul_one]
  have e := D.b23
  rw [e2] at e
  have a : s1 * s3 * s1 = s3 := by
    calc s1 * s3 * s1 = s3 * s1 * s1 := by rw [D.c13]
      _ = s3 := by rw [mul_assoc, D.h1, mul_one]
  have b : s3 * s1 * s3 = s1 := by
    calc s3 * s1 * s3 = s1 * s3 * s3 := by rw [← D.c13]
      _ = s1 := by rw [mul_assoc, D.h3, mul_one]
  rw [a, b] at e
  apply D.n13
  rw [e, D.h1]

theorem s12_pow3 : (s1 * s2) ^ 3 = 1 := by
  calc (s1 * s2) ^ 3 = (s1 * s2 * s1) * s2 * (s1 * s2) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (s2 * s1 * s2) * s2 * (s1 * s2) := by rw [D.b12]
    _ = s2 * s1 * (s2 * s2) * (s1 * s2) := by group
    _ = s2 * (s1 * s1) * s2 := by rw [D.h2]; group
    _ = 1 := by rw [D.h1, mul_one, D.h2]

theorem orderOf_s12 : orderOf (s1 * s2) = 3 :=
  orderOf_eq_prime D.s12_pow3 D.s12_ne

theorem w_sq : (s1 * s2 * s3) ^ 2 = s2 * (s1 * s3) * s2 := by
  calc (s1 * s2 * s3) ^ 2 = s1 * s2 * (s3 * s1) * s2 * s3 := by
        simp only [pow_two, mul_assoc]
    _ = s1 * s2 * (s1 * s3) * s2 * s3 := by rw [D.c13]
    _ = (s1 * s2 * s1) * s3 * s2 * s3 := by group
    _ = (s2 * s1 * s2) * (s3 * s2 * s3) := by rw [D.b12]; group
    _ = (s2 * s1 * s2) * (s2 * s3 * s2) := by rw [D.b23]
    _ = s2 * s1 * (s2 * s2) * s3 * s2 := by group
    _ = s2 * (s1 * s3) * s2 := by rw [D.h2]; group

theorem orderOf_w : orderOf (s1 * s2 * s3) = 4 := by
  have h2 : (s1 * s2 * s3) ^ 2 ≠ 1 := by
    rw [D.w_sq]
    intro h
    apply D.n13
    calc s1 * s3 = (s2 * s2) * (s1 * s3) * (s2 * s2) := by rw [D.h2]; group
      _ = s2 * (s2 * (s1 * s3) * s2) * s2 := by group
      _ = 1 := by rw [h]; group; exact D.h2
  have h4 : (s1 * s2 * s3) ^ 4 = 1 := by
    have : (s1 * s2 * s3) ^ 4 = ((s1 * s2 * s3) ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this, D.w_sq, pow_two]
    calc s2 * (s1 * s3) * s2 * (s2 * (s1 * s3) * s2)
        = s2 * (s1 * s3) * (s2 * s2) * (s1 * s3) * s2 := by group
      _ = s2 * ((s1 * s3) * (s1 * s3)) * s2 := by rw [D.h2]; group
      _ = s2 * (s1 * (s3 * s1) * s3) * s2 := by group
      _ = s2 * (s1 * (s1 * s3) * s3) * s2 := by rw [D.c13]
      _ = s2 * ((s1 * s1) * (s3 * s3)) * s2 := by group
      _ = 1 := by rw [D.h1, D.h3, mul_one, mul_one, D.h2]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

theorem s12_sq : (s1 * s2) ^ 2 = s2 * s1 := by
  apply mul_right_cancel (b := s1 * s2)
  calc (s1 * s2) ^ 2 * (s1 * s2) = 1 := by rw [← pow_succ]; exact D.s12_pow3
    _ = s2 * s1 * (s1 * s2) := by
      calc (1 : G) = s2 * (s1 * s1) * s2 := by rw [D.h1, mul_one, D.h2]
        _ = _ := by group

theorem card_cent [Finite G] (hC : Nat.card (centralizer ({t} : Set G)) ≤ 312) :
    ∃ m, Nat.card (centralizer ({t} : Set G)) = 3 * m ∧ ¬ 3 ∣ m := by
  have h13 : 13 ∣ Nat.card (centralizer ({t} : Set G)) := by
    have := orderOf_dvd_natCard (⟨t, mem_cent_of_comm rfl⟩ : centralizer ({t} : Set G))
    rwa [Subgroup.orderOf_mk, D.ht] at this
  have h3 : 3 ∣ Nat.card (centralizer ({t} : Set G)) := by
    have := orderOf_dvd_natCard (⟨s1 * s2, mem_cent_of_comm (Commute.mul_right D.t1 D.t2).eq⟩ :
      centralizer ({t} : Set G))
    rwa [Subgroup.orderOf_mk, D.orderOf_s12] at this
  have h4 : 4 ∣ Nat.card (centralizer ({t} : Set G)) := by
    have := orderOf_dvd_natCard (⟨s1 * s2 * s3, mem_cent_of_comm
      (Commute.mul_right (Commute.mul_right D.t1 D.t2) D.t3).eq⟩ : centralizer ({t} : Set G))
    rwa [Subgroup.orderOf_mk, D.orderOf_w] at this
  have hpos : 0 < Nat.card (centralizer ({t} : Set G)) := Nat.card_pos
  obtain ⟨m, hm⟩ := h3
  exact ⟨m, hm, by omega⟩

/-- all order-3 elements of `C(t)` are `C(t)`-conjugate to `s₁ s₂` -/
theorem three_conj [Finite G] (hC : Nat.card (centralizer ({t} : Set G)) ≤ 312) {u : G}
    (hu : orderOf u = 3) (huc : t * u = u * t) :
    ∃ d, t * d = d * t ∧ d * u * d⁻¹ = s1 * s2 := by
  obtain ⟨m, hm, hm3⟩ := D.card_cent hC
  let vK : centralizer ({t} : Set G) :=
    ⟨s1 * s2, mem_cent_of_comm (Commute.mul_right D.t1 D.t2).eq⟩
  let uK : centralizer ({t} : Set G) := ⟨u, mem_cent_of_comm huc⟩
  have hvK : orderOf vK = 3 := by rw [Subgroup.orderOf_mk]; exact D.orderOf_s12
  have huK : orderOf uK = 3 := by rw [Subgroup.orderOf_mk]; exact hu
  obtain ⟨g, hg⟩ := exists_conj_mem_of_isPGroup (G := centralizer ({t} : Set G)) (p := 3)
    Nat.prime_three (zpowers vK) (e := 1) (m := m)
    (by rw [Nat.card_zpowers, hvK]; simp) (by rw [hm]; ring) hm3 (s := uK)
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, huK]; simp))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg
  have key : vK ^ (n % 3) = g⁻¹ * uK * g := by
    have := zpow_mod_orderOf vK n
    rw [hvK] at this
    rw [← hn, ← this]; norm_cast
  have hdc : t * ((g⁻¹ : centralizer ({t} : Set G)) : G) = ((g⁻¹ : centralizer ({t} : Set G)) : G) * t :=
    comm_of_mem_cent (g⁻¹).2
  have hcoe : ((g⁻¹ : centralizer ({t} : Set G)) : G) * u * ((g⁻¹ : centralizer ({t} : Set G)) : G)⁻¹ =
      ((vK ^ (n % 3) : centralizer ({t} : Set G)) : G) := by
    rw [key]; simp [uK]
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with h | h | h
  · exfalso
    rw [h, zpow_zero] at key
    have : uK = 1 := by
      calc uK = g * (g⁻¹ * uK * g) * g⁻¹ := by group
        _ = 1 := by rw [← key]; group
    rw [this, orderOf_one] at huK
    omega
  · rw [h, zpow_one] at hcoe
    exact ⟨_, hdc, hcoe⟩
  · rw [h] at hcoe
    have hv2 : ((vK ^ (2 : ℤ) : centralizer ({t} : Set G)) : G) = s2 * s1 := by
      rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      simpa [vK] using D.s12_sq
    rw [hv2] at hcoe
    refine ⟨s1 * ((g⁻¹ : centralizer ({t} : Set G)) : G), (Commute.mul_right D.t1 hdc).eq, ?_⟩
    have hi : s1⁻¹ = s1 := inv_eq_of_mul_eq_one_right D.h1
    calc s1 * ((g⁻¹ : centralizer ({t} : Set G)) : G) * u * (s1 * ((g⁻¹ : centralizer ({t} : Set G)) : G))⁻¹
        = s1 * (((g⁻¹ : centralizer ({t} : Set G)) : G) * u *
            ((g⁻¹ : centralizer ({t} : Set G)) : G)⁻¹) * s1⁻¹ := by group
      _ = s1 * s2 := by rw [hcoe, hi]; calc s1 * (s2 * s1) * s1 = s1 * s2 * (s1 * s1) := by group
                                                                _ = s1 * s2 := by rw [D.h1, mul_one]

omit D in
theorem orderOf_conj' (c s : G) : orderOf (c * s * c⁻¹) = orderOf s :=
  (SemiconjBy.orderOf_eq c (by simp [SemiconjBy, mul_assoc])).symm

theorem exists_cube_eq [Finite G] (hdvd : 13 ∣ Nat.card G) (hnd : ¬ 13 ^ 2 ∣ Nat.card G) {s : G}
    (hs : orderOf s = 39) : ∃ c, (c * s * c⁻¹) ^ 3 = t := by
  have ha : orderOf (s ^ 3) = 13 := by
    rw [orderOf_pow' _ (by norm_num), hs]; norm_num
  obtain ⟨y, k, hk0, hk13, hy⟩ := exists_conj_eq_pow (by decide : Nat.Prime 13) hdvd hnd D.ht ha
  have hex : ∀ k < 13, 0 < k → ∃ j < 13, 2 ^ j % 13 = k := by decide
  obtain ⟨j, -, hjk⟩ := hex k hk13 hk0
  have hxj := conj_pow_pow_eq D.hx j
  have hp : t ^ (2 ^ j) = t ^ k := by rw [← pow_mod_orderOf t (2 ^ j), D.ht, hjk]
  refine ⟨(x ^ j)⁻¹ * y, ?_⟩
  calc ((x ^ j)⁻¹ * y * s * ((x ^ j)⁻¹ * y)⁻¹) ^ 3
      = (x ^ j)⁻¹ * (y * s ^ 3 * y⁻¹) * x ^ j := by
        rw [show (x ^ j)⁻¹ * y * s * ((x ^ j)⁻¹ * y)⁻¹ = ((x ^ j)⁻¹ * y) * s * ((x ^ j)⁻¹ * y)⁻¹ from rfl,
          conj_pow]; group
    _ = (x ^ j)⁻¹ * (x ^ j * t * (x ^ j)⁻¹) * x ^ j := by rw [hy, ← hp, hxj]
    _ = t := by group

/-- **Order-39 elements are conjugate.** -/
theorem order39_conj [Finite G] (hdvd : 13 ∣ Nat.card G) (hnd : ¬ 13 ^ 2 ∣ Nat.card G)
    (hC : Nat.card (centralizer ({t} : Set G)) ≤ 312) {s s' : G} (hs : orderOf s = 39)
    (hs' : orderOf s' = 39) : IsConj s s' := by
  obtain ⟨c, hc⟩ := D.exists_cube_eq hdvd hnd hs
  obtain ⟨c', hc'⟩ := D.exists_cube_eq hdvd hnd hs'
  have key : ∀ a : G, orderOf a = 39 → a ^ 3 = t →
      ∃ u : G, orderOf u = 3 ∧ t * u = u * t ∧ a = t ^ 9 * u := by
    intro a ha h3
    refine ⟨a ^ 13, ?_, ?_, ?_⟩
    · rw [orderOf_pow' _ (by norm_num), ha]; norm_num
    · rw [← h3, ← pow_add, ← pow_add, add_comm]
    · have h39 : a ^ 39 = 1 := ha ▸ pow_orderOf_eq_one a
      calc a = a ^ 27 * a ^ 13 := by
            rw [← pow_add, show 27 + 13 = 39 + 1 by norm_num, pow_succ, h39, one_mul]
        _ = t ^ 9 * a ^ 13 := by rw [← h3, ← pow_mul]
  obtain ⟨u, hu, htu, hau⟩ := key _ (by rw [orderOf_conj', hs]) hc
  obtain ⟨u', hu', htu', hau'⟩ := key _ (by rw [orderOf_conj', hs']) hc'
  obtain ⟨d1, hd1c, hd1⟩ := D.three_conj hC hu htu
  obtain ⟨d2, hd2c, hd2⟩ := D.three_conj hC hu' htu'
  set d := d2⁻¹ * d1 with hd
  have hdc : t * d = d * t := by
    have h2 : Commute t d2⁻¹ := (Commute.inv_right (show Commute t d2 from hd2c))
    exact (h2.mul_right (show Commute t d1 from hd1c)).eq
  have hdu : d * u * d⁻¹ = u' := by
    rw [hd]
    calc d2⁻¹ * d1 * u * (d2⁻¹ * d1)⁻¹ = d2⁻¹ * (d1 * u * d1⁻¹) * d2 := by group
      _ = u' := by rw [hd1, ← hd2]; group
  have hdt : d * t ^ 9 * d⁻¹ = t ^ 9 := by
    rw [mul_inv_eq_iff_eq_mul]
    exact (Commute.pow_right (show Commute d t from hdc.symm) 9).eq
  have hda : d * (c * s * c⁻¹) * d⁻¹ = c' * s' * c'⁻¹ := by
    rw [hau, hau']
    calc d * (t ^ 9 * u) * d⁻¹ = (d * t ^ 9 * d⁻¹) * (d * u * d⁻¹) := by group
      _ = t ^ 9 * u' := by rw [hdt, hdu]
  have h1 : IsConj s (c * s * c⁻¹) := isConj_iff.2 ⟨c, rfl⟩
  have h2 : IsConj (c' * s' * c'⁻¹) s' := (isConj_iff.2 ⟨c', rfl⟩ : IsConj s' _).symm
  exact (h1.trans (isConj_iff.2 ⟨d, hda⟩)).trans h2

end Data

end CFSG.LeanEval.Ore.Cover39
