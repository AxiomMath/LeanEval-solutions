module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Abstract lemma for `CgLp` with a cyclic Sylow `p` and a Klein-four type centraliser

`C` finite, `t` central of order 2, `p ∥ |C|`, `|C_C(y)| ≤ 4p` for order-`p` elements `y`, and a
witness `u ≠ t` involution commuting with a fixed `y0` of order `p`.  Then every `g` with
`p ∣ orderOf g` has order `p` or `2p`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {C : Type*} [Group C]

theorem involution_eq_pow_of_zpowers {g a : C} {m : ℕ} (hg : orderOf g = 2 * m)
    (ha : a ∈ Subgroup.zpowers g) (ha2 : a * a = 1) (ha1 : a ≠ 1) : a = g ^ m := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  have h2k : g ^ (2 * k) = 1 := by rw [zpow_mul', zpow_two, ha2]
  have hd : ((2 * m : ℕ) : ℤ) ∣ 2 * k := by
    rw [← hg]; exact orderOf_dvd_iff_zpow_eq_one.2 h2k
  have hm : (m : ℤ) ∣ k := by
    have : (2 : ℤ) * m ∣ 2 * k := by simpa using hd
    exact (mul_dvd_mul_iff_left (by norm_num)).1 this
  obtain ⟨j, rfl⟩ := hm
  have hgm : (g ^ m) * (g ^ m) = 1 := by
    rw [← pow_add, ← two_mul, ← hg, pow_orderOf_eq_one]
  have e : g ^ ((m : ℤ) * j) = (g ^ m) ^ j := by rw [zpow_mul, zpow_natCast]
  have hsq : ∀ i : ℤ, (g ^ m) ^ (2 * i) = 1 := by
    intro i; rw [zpow_mul, zpow_two, hgm, one_zpow]
  rw [e]
  rcases Int.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exfalso; apply ha1
    rw [e, ← two_mul, hsq]
  · rw [zpow_add, hsq, one_mul, zpow_one]

theorem cyc_syl_dih [Finite C] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (t y0 u : C)
    (ht : orderOf t = 2) (htc : ∀ c : C, c * t = t * c) (hy0 : orderOf y0 = p)
    (hu2 : u * u = 1) (hut : u ≠ t) (hu1 : u ≠ 1) (huy : u * y0 = y0 * u)
    (hdvd : p ∣ Nat.card C) (hnd : ¬ p ^ 2 ∣ Nat.card C)
    (hZ : ∀ y : C, orderOf y = p → Nat.card (Subgroup.centralizer ({y} : Set C)) ≤ 4 * p)
    (g : C) (hg : p ∣ orderOf g) : orderOf g = p ∨ orderOf g = 2 * p := by
  have hyo := orderOf_pow_div_prime hp hg (isOfFinOrder_of_finite g)
  set y := g ^ (orderOf g / p) with hy
  obtain ⟨x, k, hk0, hkp, hxy⟩ := exists_conj_eq_pow hp hdvd hnd hy0 hyo
  have hy' : y = x⁻¹ * y0 ^ k * x := by rw [← hxy]; group
  set u' := x⁻¹ * u * x with hu'
  have hcu : Commute u (y0 ^ k) := Commute.pow_right huy k
  have hu'y : u' * y = y * u' := by
    rw [hy', hu']
    calc x⁻¹ * u * x * (x⁻¹ * y0 ^ k * x) = x⁻¹ * (u * y0 ^ k) * x := by group
      _ = x⁻¹ * (y0 ^ k * u) * x := by rw [hcu.eq]
      _ = _ := by group
  have hu'2 : u' * u' = 1 := by
    rw [hu']; calc x⁻¹ * u * x * (x⁻¹ * u * x) = x⁻¹ * (u * u) * x := by group
      _ = 1 := by rw [hu2]; group
  have hu'1 : u' ≠ 1 := by
    intro h; apply hu1
    have : u = x * u' * x⁻¹ := by rw [hu']; group
    rw [this, h]; group
  have hxt : x * t * x⁻¹ = t := by rw [htc x, mul_inv_cancel_right]
  have hu't : u' ≠ t := by
    intro h; apply hut
    have : u = x * u' * x⁻¹ := by rw [hu']; group
    rw [this, h, hxt]
  have hgZ : g ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 (Commute.self_pow g _).eq
  have htZ : t ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 (htc y).symm
  have hu'Z : u' ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 hu'y
  have hyt : Commute y t := htc y
  have hytZ : y * t ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl y).mul_right hyt).eq.symm
  have hcop : Nat.Coprime (orderOf y) (orderOf t) := by
    rw [hyo, ht]; exact (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have hyto : orderOf (y * t) = p * 2 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hyt hcop, hyo, ht]
  have hd2 : p * 2 ∣ Nat.card (Subgroup.centralizer ({y} : Set C)) := by
    rw [← hyto]; exact Subgroup.orderOf_dvd_natCard _ hytZ
  have hle := hZ y hyo
  have hpos : 0 < Nat.card (Subgroup.centralizer ({y} : Set C)) := Nat.card_pos
  have hdg : orderOf g ∣ Nat.card (Subgroup.centralizer ({y} : Set C)) :=
    Subgroup.orderOf_dvd_natCard _ hgZ
  obtain ⟨c, hc⟩ := hg
  obtain ⟨a, ha⟩ := hd2
  have hp0 := hp.pos
  have ha12 : a = 1 ∨ a = 2 := by
    have : p * 2 * a ≤ 4 * p := ha ▸ hle
    have h1 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at ha; omega
      · exact h
    have h2 : p * (2 * a) ≤ p * 4 := by
      calc p * (2 * a) = p * 2 * a := by ring
        _ ≤ 4 * p := this
        _ = p * 4 := by ring
    have := Nat.le_of_mul_le_mul_left h2 hp0
    omega
  rw [ha, hc] at hdg
  rcases ha12 with rfl | rfl
  · have : c ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hp0 (by simpa [mul_comm, mul_assoc] using hdg)
    have hc2 : c ≤ 2 := Nat.le_of_dvd (by norm_num) this
    have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => by
      rw [h] at hc; exact absurd hc (orderOf_pos g).ne')
    interval_cases c
    · left; omega
    · right; omega
  · have : c ∣ 4 := Nat.dvd_of_mul_dvd_mul_left hp0 (by
      have : p * c ∣ p * 4 := by
        have h4 : p * 2 * 2 = p * 4 := by ring
        rwa [h4] at hdg
      exact this)
    have hc4 : c ≤ 4 := Nat.le_of_dvd (by norm_num) this
    have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h => by
      rw [h] at hc; exact absurd hc (orderOf_pos g).ne')
    interval_cases c
    · left; omega
    · right; omega
    · omega
    · exfalso
      -- orderOf g = 4p = |Zc|: the centraliser is cyclic, but it has two involutions t, u'
      have hzg : Subgroup.zpowers g = Subgroup.centralizer ({y} : Set C) := by
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hgZ)
        rw [Nat.card_zpowers, hc]; omega
      have hgo : orderOf g = 2 * (2 * p) := by omega
      have e1 := involution_eq_pow_of_zpowers hgo (hzg ▸ htZ)
        (by rw [← sq, ← orderOf_dvd_iff_pow_eq_one, ht]) (fun h => by
          rw [h, orderOf_one] at ht; omega)
      have e2 := involution_eq_pow_of_zpowers hgo (hzg ▸ hu'Z) hu'2 hu'1
      exact hu't (e2.trans e1.symm)

theorem comm_of_index_two {Z : Type*} [Group Z] [Finite Z] (a u g : Z)
    (hcard : Nat.card Z = 2 * orderOf a) (hac : ∀ z : Z, z * a = a * z) (hu2 : u * u = 1)
    (hu : u ∉ Subgroup.zpowers a) : g * u = u * g := by
  have hidx : (Subgroup.zpowers a).index = 2 := by
    have h := Subgroup.card_mul_index (Subgroup.zpowers a)
    rw [Nat.card_zpowers] at h
    have hpos : 0 < orderOf a := orderOf_pos a
    have : orderOf a * (Subgroup.zpowers a).index = orderOf a * 2 := by rw [h, hcard]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu2
  have hcomm : ∀ k : ℤ, a ^ k * u = u * a ^ k := fun k => by
    have := (Commute.zpow_left (show Commute a u from (hac u).symm) k)
    exact this.eq
  by_cases hg : g ∈ Subgroup.zpowers a
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact hcomm k
  · have hgu : g * u ∈ Subgroup.zpowers a := by
      rw [Subgroup.mul_mem_iff_of_index_two hidx]
      exact ⟨fun h => absurd h hg, fun h => absurd h hu⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hgu
    have hg' : g = a ^ k * u := by
      calc g = g * u * u := by rw [mul_assoc, hu2, mul_one]
        _ = a ^ k * u := by rw [← hk]
    rw [hg']
    calc a ^ k * u * u = a ^ k := by rw [mul_assoc, hu2, mul_one]
      _ = u * (a ^ k * u) := by rw [← mul_assoc, ← hcomm k, mul_assoc, hu2, mul_one]

theorem cyc_syl_comm [Finite C] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (t y0 u : C)
    (ht : orderOf t = 2) (htc : ∀ c : C, c * t = t * c) (hy0 : orderOf y0 = p)
    (hu2 : u * u = 1) (hut : u ≠ t) (hu1 : u ≠ 1) (huy : u * y0 = y0 * u)
    (hdvd : p ∣ Nat.card C) (hnd : ¬ p ^ 2 ∣ Nat.card C)
    (hZ : ∀ y : C, orderOf y = p → Nat.card (Subgroup.centralizer ({y} : Set C)) ≤ 4 * p)
    (g : C) (hg : p ∣ orderOf g) :
    ∃ c : C, (c * u * c⁻¹) * g = g * (c * u * c⁻¹) := by
  have hyo := orderOf_pow_div_prime hp hg (isOfFinOrder_of_finite g)
  set y := g ^ (orderOf g / p) with hy
  obtain ⟨x, k, hk0, hkp, hxy⟩ := exists_conj_eq_pow hp hdvd hnd hy0 hyo
  have hy' : y = x⁻¹ * y0 ^ k * x := by rw [← hxy]; group
  set u' := x⁻¹ * u * x with hu'
  have hcu : Commute u (y0 ^ k) := Commute.pow_right huy k
  have hu'y : u' * y = y * u' := by
    rw [hy', hu']
    calc x⁻¹ * u * x * (x⁻¹ * y0 ^ k * x) = x⁻¹ * (u * y0 ^ k) * x := by group
      _ = x⁻¹ * (y0 ^ k * u) * x := by rw [hcu.eq]
      _ = _ := by group
  have hu'2 : u' * u' = 1 := by
    rw [hu']; calc x⁻¹ * u * x * (x⁻¹ * u * x) = x⁻¹ * (u * u) * x := by group
      _ = 1 := by rw [hu2]; group
  have hu'1 : u' ≠ 1 := by
    intro h; apply hu1
    have : u = x * u' * x⁻¹ := by rw [hu']; group
    rw [this, h]; group
  have hxt : x * t * x⁻¹ = t := by rw [htc x, mul_inv_cancel_right]
  have hu't : u' ≠ t := by
    intro h; apply hut
    have : u = x * u' * x⁻¹ := by rw [hu']; group
    rw [this, h, hxt]
  have hgZ : g ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 (Commute.self_pow g _).eq
  have htZ : t ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 (htc y).symm
  have hu'Z : u' ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 hu'y
  have hyt : Commute y t := htc y
  have hytZ : y * t ∈ Subgroup.centralizer ({y} : Set C) :=
    Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl y).mul_right hyt).eq.symm
  have hcop : Nat.Coprime (orderOf y) (orderOf t) := by
    rw [hyo, ht]; exact (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have hyto : orderOf (y * t) = p * 2 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hyt hcop, hyo, ht]
  have hd2 : p * 2 ∣ Nat.card (Subgroup.centralizer ({y} : Set C)) := by
    rw [← hyto]; exact Subgroup.orderOf_dvd_natCard _ hytZ
  have hle := hZ y hyo
  have hpos : 0 < Nat.card (Subgroup.centralizer ({y} : Set C)) := Nat.card_pos
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := hd2
  have ha12 : a = 1 ∨ a = 2 := by
    have : p * 2 * a ≤ 4 * p := ha ▸ hle
    have h1 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at ha; omega
      · exact h
    have h2 : p * (2 * a) ≤ p * 4 := by
      calc p * (2 * a) = p * 2 * a := by ring
        _ ≤ 4 * p := this
        _ = p * 4 := by ring
    have := Nat.le_of_mul_le_mul_left h2 hp0
    omega
  let Z := Subgroup.centralizer ({y} : Set C)
  let aZ : Z := ⟨y * t, hytZ⟩
  let uZ : Z := ⟨u', hu'Z⟩
  let tZ : Z := ⟨t, htZ⟩
  let gZ : Z := ⟨g, hgZ⟩
  have haZo : orderOf aZ = 2 * p := by rw [Subgroup.orderOf_mk, hyto]; ring
  have ht2 : t * t = 1 := by rw [← sq, ← ht]; exact pow_orderOf_eq_one t
  have htpow : (y * t) ^ p = t := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact ⟨p / 2, by omega⟩
    rw [hyt.mul_pow, ← hyo, pow_orderOf_eq_one, one_mul]
    rw [hyo, hk, pow_succ, pow_mul, sq, ht2, one_pow, one_mul]
  have htZpow : tZ = aZ ^ p := Subtype.ext (by
    show t = (y * t) ^ p
    exact htpow.symm)
  have hu'2Z : uZ * uZ = 1 := Subtype.ext hu'2
  have hu'1Z : uZ ≠ 1 := fun h => hu'1 (congrArg Subtype.val h)
  have hnot : uZ ∉ Subgroup.zpowers aZ := by
    intro h
    have e1 := involution_eq_pow_of_zpowers haZo h hu'2Z hu'1Z
    apply hu't
    have : uZ = tZ := e1.trans htZpow.symm
    exact congrArg Subtype.val this
  have hcZ : Nat.card Z = p * 2 * a := ha
  have hcardZ : Nat.card Z = 2 * orderOf aZ := by
    rcases ha12 with h1 | h2
    · exfalso
      apply hnot
      have : Subgroup.zpowers aZ = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, haZo, hcZ, h1]; ring
      rw [this]; exact Subgroup.mem_top _
    · rw [haZo, hcZ, h2]; ring
  have hac : ∀ z : Z, z * aZ = aZ * z := by
    intro z
    apply Subtype.ext
    have h1 : z.1 * y = y * z.1 := Subgroup.mem_centralizer_singleton_iff.1 z.2
    have h2 : z.1 * t = t * z.1 := htc z.1
    show z.1 * (y * t) = y * t * z.1
    rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  have hcomm := comm_of_index_two aZ uZ gZ hcardZ hac hu'2Z hnot
  refine ⟨x⁻¹, ?_⟩
  have h := congrArg Subtype.val hcomm
  have e : x⁻¹ * u * x⁻¹⁻¹ = u' := by rw [hu', inv_inv]
  rw [e]
  exact h.symm

end CFSG.LeanEval.Ore
