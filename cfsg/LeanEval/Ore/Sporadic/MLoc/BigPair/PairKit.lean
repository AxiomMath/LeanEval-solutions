module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Assembly
public import LeanEval.Ore.Sporadic.MLoc.BigPair.TwoRefine
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Orbit13

/-!
# Pair kit

From `p ∣ ord g`, `q ∣ ord g` we get commuting `y`, `z` of orders `p`, `q`; a normaliser word for
`p` transfers to `y`; then the normaliser lemma (a)/(b), the 2-refinement, or the 13-orbit route.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

variable {G : Type*} [Group G] [Finite G]

/-- elements `r`, `q` of orders `r`, `q` never commute -/
@[expose] def NoOrderCommute (G : Type*) [Group G] (r q : ℕ) : Prop :=
  ∀ t z : G, orderOf t = r → orderOf z = q → t * z ≠ z * t

theorem exists_yz {g : G} {p q : ℕ} (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) :
    ∃ y z : G, orderOf y = p ∧ orderOf z = q ∧ Commute y z :=
  ⟨g ^ (orderOf g / p), g ^ (orderOf g / q), orderOf_pow_orderOf_div (orderOf_pos g).ne' hpg,
    orderOf_pow_orderOf_div (orderOf_pos g).ne' hqg, (Commute.refl g).pow_pow _ _⟩

/-- a word for `p` transfers to any element of order `p` -/
theorem word_transfer {p n : ℕ} (hp : p.Prime) (hw : HasNormWord G p n)
    (hpnd : ¬ p ^ 2 ∣ Nat.card G) {y : G} (hy : orderOf y = p) :
    ∃ (g : G) (k : ℕ), g * y * g⁻¹ = y ^ k ∧ orderOf (k : ZMod p) = n := by
  obtain ⟨y0, g0, k, hy0, hg0, hk⟩ := hw
  have hpd : p ∣ Nat.card G := hy ▸ orderOf_dvd_natCard y
  obtain ⟨x, j, -, -, hx⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow hp hpd hpnd hy0 hy
  refine ⟨x⁻¹ * g0 * x, k, ?_, hk⟩
  have h1 : y = x⁻¹ * y0 ^ j * x := by rw [← hx]; group
  have h2 : (x⁻¹ * g0 * x) * y * (x⁻¹ * g0 * x)⁻¹ = x⁻¹ * (g0 * y0 ^ j * g0⁻¹) * x := by
    rw [h1]; group
  have h3 : y ^ k = x⁻¹ * (y0 ^ j) ^ k * x := by
    have := conj_pow (a := x⁻¹) (b := y0 ^ j) (i := k)
    rw [h1]; simpa using this
  have h4 : g0 * y0 ^ j * g0⁻¹ = (y0 ^ j) ^ k := by
    rw [← conj_pow, hg0, ← pow_mul, ← pow_mul, mul_comm]
  rw [h2, h3, h4]

theorem commute_zpowers {y z : G} (h : Commute y z) : ∀ x ∈ Subgroup.zpowers z, Commute x y := by
  intro x hx
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact (h.symm).zpow_left i

theorem card_zpowers_eq {z : G} {q : ℕ} (hz : orderOf z = q) :
    Nat.card (Subgroup.zpowers z) = q := by rw [Nat.card_zpowers, hz]

/-- route (a): an element of order `r` commuting with `z` -/
theorem route_a {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWord G p n) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r n) {y z : G} (hy : orderOf y = p)
    (hz : orderOf z = q) (hyz : Commute y z) : ∃ h : G, orderOf h = r ∧ Commute h z := by
  obtain ⟨g, k, hg, hk⟩ := word_transfer hp hw hpnd hy
  obtain ⟨h, hh, hC⟩ := exists_orderOf_eq_prime_centralizer hq hy (card_zpowers_eq hz) hqnd
    (commute_zpowers hyz) hg hr (by rw [hk]; exact hv)
  exact ⟨h, hh, (Subgroup.mem_centralizer_iff.1 hC z (Subgroup.mem_zpowers z)).symm⟩

/-- route (b): an `r`-power element of `C(z)` normalising `⟨y⟩` and not centralising `y` -/
theorem route_b {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWord G p n) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r n) {y z : G} (hy : orderOf y = p)
    (hz : orderOf z = q) (hyz : Commute y z) :
    ∃ h : G, Commute h z ∧ ¬ Commute h y ∧ (∃ j : ℕ, orderOf h = r ^ j) ∧
      h * y * h⁻¹ ∈ Subgroup.zpowers y := by
  obtain ⟨g, k, hg, hk⟩ := word_transfer hp hw hpnd hy
  obtain ⟨h, hC, hnc, hj, hn⟩ := exists_centralizer_rPower_not_commute hq hy (card_zpowers_eq hz)
    hqnd (commute_zpowers hyz) hg hr (by rw [hk]; exact hv)
  exact ⟨h, (Subgroup.mem_centralizer_iff.1 hC z (Subgroup.mem_zpowers z)).symm, hnc, hj, hn⟩

/-- two commuting elements of coprime orders: product has the product order -/
theorem orderOf_mul_of_commute {a b : G} {m n : ℕ} (ha : orderOf a = m) (hb : orderOf b = n)
    (hc : Commute a b) (hmn : m.Coprime n) : orderOf (a * b) = m * n := by
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; exact hmn), ha, hb]

/-- **Cheap pair**: word for `p`, prime `r` with `v_r(q-1) < v_r(n)`, and no `r`-element
commuting with a `q`-element. -/
theorem pair_prime {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWord G p n) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r n) (hF : NoOrderCommute G r q) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_yz hpg hqg
  obtain ⟨h, hh, hc⟩ := route_a hp hq hr hw hpnd hqnd hv hy hz hyz
  exact hF h z hh hz hc.eq

/-- **Chained pair**: as `pair_prime`, but the `r`-element and `q`-element are excluded by a
pair statement for `(r, q)` -/
theorem pair_chain {p q n r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWord G p n) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r n) (hrq : r.Coprime q)
    (hpair : ∀ g : G, r ∣ orderOf g → q ∣ orderOf g → False) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_yz hpg hqg
  obtain ⟨h, hh, hc⟩ := route_a hp hq hr hw hpnd hqnd hv hy hz hyz
  have := orderOf_mul_of_commute hh hz hc hrq
  exact hpair (h * z) (by rw [this]; exact Dvd.intro _ rfl) (by rw [this]; exact Dvd.intro_left _ rfl)

end CFSG.LeanEval.Ore.M.BigPair
