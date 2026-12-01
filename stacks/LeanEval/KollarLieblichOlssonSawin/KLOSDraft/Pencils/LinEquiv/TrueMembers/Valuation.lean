module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Valuation theory on `k(t)` for true members of linear pencils (book E13)

Pure algebra, independent of schemes. `IsOrd k v` is the shape of `Scheme.ord · y` on a field
`K ⊇ k` (a `ℤ`-valued order function, junk value at `0`, trivial on constants). For `t ∈ K`
transcendental over `k` and `a ∈ k` with `v (t - a) > 0`, every `g ∈ k(t)ˣ` has
`v g = n * v (t - a)` with `n` independent of `v`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.TrueMembers

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K]

/-- The shape of an order function `ord_y` on `K ⊇ k`. -/
structure IsOrd (k : Type*) [Field k] [Algebra k K] (v : K → ℤ) : Prop where
  mul : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  add : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (v a) (v b) ≤ v (a + b)
  const : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 0

/-- The valuation ring `F ∩ 𝒪_v` of an order function `v` on `K`, restricted to a subfield `F`. -/
def ringOf (F : IntermediateField k K) (v : K → ℤ) : Set K := {g | g ∈ F ∧ (g = 0 ∨ 0 ≤ v g)}

namespace IsOrd

variable {v : K → ℤ} (hv : IsOrd k v)
include hv

theorem one : v 1 = 0 := by
  have h := hv.mul (one_ne_zero (α := K)) (one_ne_zero (α := K))
  rw [mul_one] at h
  omega

theorem neg {a : K} (ha : a ≠ 0) : v (-a) = v a := by
  have h1 : v (-1 : K) = 0 := by
    have h := hv.mul (neg_ne_zero.2 (one_ne_zero (α := K))) (neg_ne_zero.2 (one_ne_zero (α := K)))
    rw [neg_mul_neg, mul_one, hv.one] at h
    omega
  have := hv.mul (neg_ne_zero.2 (one_ne_zero (α := K))) ha
  rw [neg_one_mul, h1] at this
  omega

theorem inv {a : K} (ha : a ≠ 0) : v a⁻¹ = - v a := by
  have h := hv.mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, hv.one] at h
  omega

theorem div {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : v (a / b) = v a - v b := by
  rw [div_eq_mul_inv, hv.mul ha (inv_ne_zero hb), hv.inv hb]
  ring

theorem pow {a : K} (ha : a ≠ 0) (n : ℕ) : v (a ^ n) = n * v a := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem add_of_lt {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : v a < v b) :
    a + b ≠ 0 ∧ v (a + b) = v a := by
  have hab : a + b ≠ 0 := by
    intro h0
    have : b = -a := by linear_combination h0
    rw [this, hv.neg ha] at h
    exact lt_irrefl _ h
  refine ⟨hab, le_antisymm ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 := hv.add hab (neg_ne_zero.2 hb) (by simpa using ha)
    rw [hv.neg hb] at h1
    simp only [add_neg_cancel_right] at h1
    have := lt_min hlt h
    omega
  · have := hv.add ha hb hab
    rwa [min_eq_left h.le] at this

theorem sub_of_lt {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : v a < v b) :
    a - b ≠ 0 ∧ v (a - b) = v a := by
  rw [sub_eq_add_neg]
  have := hv.add_of_lt ha (neg_ne_zero.2 hb) (by rwa [hv.neg hb])
  exact this

end IsOrd

/-- `x = 0` or `v x ≥ 0`: membership in the valuation ring. -/
def Nn (v : K → ℤ) (x : K) : Prop := x = 0 ∨ 0 ≤ v x

variable {v : K → ℤ}

theorem Nn.add (hv : IsOrd k v) {x y : K} (hx : Nn v x) (hy : Nn v y) : Nn v (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  have hx' := hx.resolve_left hx0
  have hy' := hy.resolve_left hy0
  by_cases h : x + y = 0
  · exact Or.inl h
  · exact Or.inr (le_trans (le_min hx' hy') (hv.add hx0 hy0 h))

theorem Nn.mul (hv : IsOrd k v) {x y : K} (hx : Nn v x) (hy : Nn v y) : Nn v (x * y) := by
  rcases hx with rfl | hx
  · simp [Nn]
  rcases hy with rfl | hy
  · simp [Nn]
  by_cases hx0 : x = 0
  · simp [hx0, Nn]
  by_cases hy0 : y = 0
  · simp [hy0, Nn]
  exact Or.inr (by rw [hv.mul hx0 hy0]; omega)

theorem Nn.alg (hv : IsOrd k v) (c : k) : Nn v (algebraMap k K c) := by
  by_cases hc : c = 0
  · simp [hc, Nn]
  · exact Or.inr (by rw [hv.const c hc])

theorem Nn.aeval (hv : IsOrd k v) {t : K} (ht : Nn v t) (p : k[X]) : Nn v (Polynomial.aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hv hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have : Nn v (t ^ n) := by
      induction n with
      | zero => simpa [Nn, hv.one] using Or.inr (le_of_eq hv.one.symm)
      | succ n ih => rw [pow_succ]; exact ih.mul hv ht
    exact (Nn.alg hv c).mul hv this

/-- A polynomial in `t` not vanishing at `a` is a unit for `v` when `v (t - a) > 0`. -/
theorem val_aeval_eq_zero (hv : IsOrd k v) {t : K} (ht : Transcendental k t) {a : k}
    (hta : 0 < v (t - algebraMap k K a)) (p : k[X]) (hp : p.eval a ≠ 0) :
    Polynomial.aeval t p ≠ 0 ∧ v (Polynomial.aeval t p) = 0 := by
  have hinj := transcendental_iff_injective.1 ht
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hne : Polynomial.aeval t p ≠ 0 := (map_ne_zero_iff _ hinj).2 hp0
  refine ⟨hne, ?_⟩
  have hta0 : t - algebraMap k K a ≠ 0 := by
    have : t ≠ algebraMap k K a := fun h => by
      have := hinj (a₁ := X) (a₂ := C a) (by simpa using h)
      exact absurd this (by simp [Polynomial.X_ne_C])
    exact sub_ne_zero.2 this
  have hnn : Nn v t := by
    have : t = (t - algebraMap k K a) + algebraMap k K a := by ring
    rw [this]
    exact Nn.add hv (Or.inr hta.le) (Nn.alg hv a)
  set q := (p - C (p.eval a)) /ₘ (X - C a) with hq
  have hroot : (p - C (p.eval a)).IsRoot a := by simp
  have hpq : p = C (p.eval a) + (X - C a) * q := by
    rw [hq, Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot]; ring
  have hc0 : algebraMap k K (p.eval a) ≠ 0 := by simpa using hp
  have hexp : Polynomial.aeval t p = algebraMap k K (p.eval a) +
      (t - algebraMap k K a) * Polynomial.aeval t q := by
    conv_lhs => rw [hpq]
    simp
  rcases (Nn.aeval hv hnn q) with hq0 | hq1
  · rw [hexp, hq0, mul_zero, add_zero, hv.const _ hp]
  · by_cases hq00 : Polynomial.aeval t q = 0
    · rw [hexp, hq00, mul_zero, add_zero, hv.const _ hp]
    · have hw : (t - algebraMap k K a) * Polynomial.aeval t q ≠ 0 := mul_ne_zero hta0 hq00
      have hvw : v ((t - algebraMap k K a) * Polynomial.aeval t q) > 0 := by
        rw [hv.mul hta0 hq00]; omega
      have hvc : v (algebraMap k K (p.eval a)) < v ((t - algebraMap k K a) * Polynomial.aeval t q) := by
        rw [hv.const _ hp]; exact hvw
      rw [hexp]
      rw [(hv.add_of_lt hc0 hw hvc).2, hv.const _ hp]

/-- Every element of `k(t)ˣ` has `v g = n * v (t - a)` with `n` independent of `v`. -/
theorem exists_val_eq {t : K} (ht : Transcendental k t) (a : k) {g : K}
    (hg : g ∈ IntermediateField.adjoin k {t}) (hg0 : g ≠ 0) :
    ∃ n : ℤ, ∀ v : K → ℤ, IsOrd k v → 0 < v (t - algebraMap k K a) →
      v g = n * v (t - algebraMap k K a) := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k g).1 hg
  have hr0 : r ≠ 0 := by rintro rfl; simp [hrs] at hg0
  have hs0 : s ≠ 0 := by rintro rfl; simp [hrs] at hg0
  obtain ⟨r₁, hr₁, hr₁d⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 a
  obtain ⟨s₁, hs₁, hs₁d⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd s hs0 a
  have hr₁e : r₁.eval a ≠ 0 := fun h => hr₁d (Polynomial.dvd_iff_isRoot.2 h)
  have hs₁e : s₁.eval a ≠ 0 := fun h => hs₁d (Polynomial.dvd_iff_isRoot.2 h)
  refine ⟨(r.rootMultiplicity a : ℤ) - s.rootMultiplicity a, fun v hv hta => ?_⟩
  have hinj := transcendental_iff_injective.1 ht
  have hta0 : t - algebraMap k K a ≠ 0 := by
    have : t ≠ algebraMap k K a := fun h => by
      have := hinj (a₁ := X) (a₂ := C a) (by simpa using h)
      exact absurd this (by simp [Polynomial.X_ne_C])
    exact sub_ne_zero.2 this
  obtain ⟨hA, hA0⟩ := val_aeval_eq_zero hv ht hta r₁ hr₁e
  obtain ⟨hB, hB0⟩ := val_aeval_eq_zero hv ht hta s₁ hs₁e
  have hexpr : Polynomial.aeval t r = (t - algebraMap k K a) ^ r.rootMultiplicity a *
      Polynomial.aeval t r₁ := by
    conv_lhs => rw [hr₁]
    simp
  have hexps : Polynomial.aeval t s = (t - algebraMap k K a) ^ s.rootMultiplicity a *
      Polynomial.aeval t s₁ := by
    conv_lhs => rw [hs₁]
    simp
  have hrne : Polynomial.aeval t r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr0
  have hsne : Polynomial.aeval t s ≠ 0 := (map_ne_zero_iff _ hinj).2 hs0
  rw [hrs, hv.div hrne hsne, hexpr, hexps,
    hv.mul (pow_ne_zero _ hta0) hA, hv.mul (pow_ne_zero _ hta0) hB, hv.pow hta0, hv.pow hta0,
    hA0, hB0]
  ring

/-! ### Places of `k(t)`: irreducible polynomials -/

theorem transcendental_ne_zero' {t : K} (ht : Transcendental k t) : t ≠ 0 := fun h =>
  ht (h ▸ isAlgebraic_zero)

/-- At a pole of `t`, a nonzero polynomial of degree `n` has order `n * v t`. -/
theorem val_aeval_of_neg (hv : IsOrd k v) {t : K} (ht : Transcendental k t) (hneg : v t < 0) :
    ∀ (n : ℕ) (q : k[X]), q ≠ 0 → q.natDegree = n →
      Polynomial.aeval t q ≠ 0 ∧ v (Polynomial.aeval t q) = n * v t := by
  have hinj := transcendental_iff_injective.1 ht
  have ht0 : t ≠ 0 := transcendental_ne_zero' ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hqn
    have hne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
    refine ⟨hne, ?_⟩
    have hc : algebraMap k K q.leadingCoeff ≠ 0 := by simpa using hq
    have hlead : v (algebraMap k K q.leadingCoeff * t ^ n) = n * v t := by
      rw [hv.mul hc (pow_ne_zero _ ht0), hv.const _ (by simpa using hq), hv.pow ht0]; ring
    have hdecomp := Polynomial.eraseLead_add_C_mul_X_pow q
    rw [hqn] at hdecomp
    by_cases h0 : q.eraseLead = 0
    · rw [h0, zero_add] at hdecomp
      rw [← hdecomp]; simpa using hlead
    · have hlt : q.eraseLead.natDegree < n := by
        rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero q with h | h
        · rwa [hqn] at h
        · exact absurd h h0
      obtain ⟨hne', hv'⟩ := ih _ hlt q.eraseLead h0 rfl
      have hA : algebraMap k K q.leadingCoeff * t ^ n ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ht0)
      have hcmp : v (algebraMap k K q.leadingCoeff * t ^ n) < v (Polynomial.aeval t q.eraseLead) := by
        rw [hlead, hv']
        have : (q.eraseLead.natDegree : ℤ) < n := by exact_mod_cast hlt
        nlinarith
      have key : Polynomial.aeval t q = algebraMap k K q.leadingCoeff * t ^ n +
          Polynomial.aeval t q.eraseLead := by
        conv_lhs => rw [← hdecomp]
        simp [add_comm]
      rw [key, (hv.add_of_lt hA hne' hcmp).2, hlead]

theorem nn_of_pos_aeval (hv : IsOrd k v) {t : K} (ht : Transcendental k t) {q : k[X]}
    (hq : q ≠ 0) (hdeg : 0 < q.natDegree) (hpos : 0 < v (Polynomial.aeval t q)) : Nn v t := by
  by_contra hcon
  have ht0 := transcendental_ne_zero' ht
  have hneg : v t < 0 := by
    by_contra h
    exact hcon (Or.inr (not_lt.1 h))
  have := (val_aeval_of_neg hv ht hneg _ q hq rfl).2
  have h2 : (q.natDegree : ℤ) * v t < 0 := by
    have : (0 : ℤ) < q.natDegree := by exact_mod_cast hdeg
    nlinarith
  omega

/-- A polynomial in `t` not divisible by a "positive" irreducible polynomial `q` is a unit for `v`. -/
theorem val_aeval_eq_zero_irred (hv : IsOrd k v) {t : K} (ht : Transcendental k t) {q : k[X]}
    (hirr : Irreducible q) (hpos : 0 < v (Polynomial.aeval t q)) (p : k[X]) (hp : ¬ q ∣ p) :
    Polynomial.aeval t p ≠ 0 ∧ v (Polynomial.aeval t p) = 0 := by
  have hinj := transcendental_iff_injective.1 ht
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero _)
  have hq0 : q ≠ 0 := hirr.ne_zero
  have hdeg : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  have hnn := nn_of_pos_aeval hv ht hq0 hdeg hpos
  have hpne : Polynomial.aeval t p ≠ 0 := (map_ne_zero_iff _ hinj).2 hp0
  have hqne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq0
  obtain ⟨u, s, hus⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hp
  have heq : Polynomial.aeval t u * Polynomial.aeval t q + Polynomial.aeval t s * Polynomial.aeval t p = 1 := by
    have := congrArg (Polynomial.aeval t) hus
    simpa using this
  have hnu := Nn.aeval hv hnn u
  have hns := Nn.aeval hv hnn s
  -- `a = u(t) q(t)` has positive order or vanishes
  have hsp : Polynomial.aeval t s * Polynomial.aeval t p ≠ 0 ∧
      v (Polynomial.aeval t s * Polynomial.aeval t p) = 0 := by
    have hrw : Polynomial.aeval t s * Polynomial.aeval t p = 1 - Polynomial.aeval t u * Polynomial.aeval t q := by
      linear_combination heq
    rw [hrw]
    by_cases hu0 : Polynomial.aeval t u = 0
    · rw [hu0]; simp [hv.one]
    · have hge := hnu.resolve_left hu0
      have ha : v (Polynomial.aeval t u * Polynomial.aeval t q) > 0 := by
        rw [hv.mul hu0 hqne]; omega
      have hane : Polynomial.aeval t u * Polynomial.aeval t q ≠ 0 := mul_ne_zero hu0 hqne
      have := hv.sub_of_lt (one_ne_zero (α := K)) hane (by rw [hv.one]; exact ha)
      exact ⟨this.1, by rw [this.2, hv.one]⟩
  obtain ⟨hne, h0⟩ := hsp
  have hs0 : Polynomial.aeval t s ≠ 0 := left_ne_zero_of_mul hne
  rw [hv.mul hs0 hpne] at h0
  have hs1 := hns.resolve_left hs0
  have hp1 := (Nn.aeval hv hnn p).resolve_left hpne
  exact ⟨hpne, by omega⟩

/-- Every element of `k(t)ˣ` has `v g = n * v (q(t))` with `n` independent of `v`. -/
theorem exists_val_eq_irred {t : K} (ht : Transcendental k t) {q : k[X]} (hirr : Irreducible q)
    {g : K} (hg : g ∈ IntermediateField.adjoin k {t}) (hg0 : g ≠ 0) :
    ∃ n : ℤ, ∀ v : K → ℤ, IsOrd k v → 0 < v (Polynomial.aeval t q) →
      v g = n * v (Polynomial.aeval t q) := by
  have hinj := transcendental_iff_injective.1 ht
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k g).1 hg
  have hr0 : r ≠ 0 := by rintro rfl; simp [hrs] at hg0
  have hs0 : s ≠ 0 := by rintro rfl; simp [hrs] at hg0
  obtain ⟨m, r₁, hr₁d, hr₁⟩ := WfDvdMonoid.max_power_factor hr0 hirr
  obtain ⟨m', s₁, hs₁d, hs₁⟩ := WfDvdMonoid.max_power_factor hs0 hirr
  refine ⟨(m : ℤ) - m', fun v hv hpos => ?_⟩
  obtain ⟨hA, hA0⟩ := val_aeval_eq_zero_irred hv ht hirr hpos r₁ hr₁d
  obtain ⟨hB, hB0⟩ := val_aeval_eq_zero_irred hv ht hirr hpos s₁ hs₁d
  have hqne : Polynomial.aeval t q ≠ 0 := (map_ne_zero_iff _ hinj).2 hirr.ne_zero
  have hrne : Polynomial.aeval t r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr0
  have hsne : Polynomial.aeval t s ≠ 0 := (map_ne_zero_iff _ hinj).2 hs0
  have hexpr : Polynomial.aeval t r = (Polynomial.aeval t q) ^ m * Polynomial.aeval t r₁ := by
    conv_lhs => rw [hr₁]
    simp
  have hexps : Polynomial.aeval t s = (Polynomial.aeval t q) ^ m' * Polynomial.aeval t s₁ := by
    conv_lhs => rw [hs₁]
    simp
  rw [hrs, hv.div hrne hsne, hexpr, hexps,
    hv.mul (pow_ne_zero _ hqne) hA, hv.mul (pow_ne_zero _ hqne) hB, hv.pow hqne, hv.pow hqne,
    hA0, hB0]
  ring

/-- A "positive" irreducible polynomial exists for a nontrivial `v` with `t` integral. -/
theorem exists_irred_pos (hv : IsOrd k v) {t : K} (ht : Transcendental k t) (hnn : Nn v t)
    {g : K} (hg : g ∈ IntermediateField.adjoin k {t}) (hg0 : g ≠ 0) (hneg : v g < 0) :
    ∃ q : k[X], Irreducible q ∧ 0 < v (Polynomial.aeval t q) := by
  have hinj := transcendental_iff_injective.1 ht
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k g).1 hg
  have hr0 : r ≠ 0 := by rintro rfl; simp [hrs] at hg0
  have hs0 : s ≠ 0 := by rintro rfl; simp [hrs] at hg0
  have hrne : Polynomial.aeval t r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr0
  have hsne : Polynomial.aeval t s ≠ 0 := (map_ne_zero_iff _ hinj).2 hs0
  rw [hrs, hv.div hrne hsne] at hneg
  have hr1 := (Nn.aeval hv hnn r).resolve_left hrne
  have hspos : 0 < v (Polynomial.aeval t s) := by omega
  clear hrs hneg hr1 hrne hg hg0 hr0
  revert hs0 hsne hspos
  refine WfDvdMonoid.induction_on_irreducible (motive := fun s => s ≠ 0 →
    Polynomial.aeval t s ≠ 0 → 0 < v (Polynomial.aeval t s) →
      ∃ q : k[X], Irreducible q ∧ 0 < v (Polynomial.aeval t q)) s ?_ ?_ ?_
  · intro h; exact absurd rfl h
  · intro u hu _ _ hp
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
    simp only [Polynomial.aeval_C] at hp
    rw [hv.const r (by rintro rfl; simp at hr)] at hp
    exact absurd hp (lt_irrefl _)
  · intro a i ha hi ih _ hne hp
    have hia : Polynomial.aeval t i ≠ 0 := (map_ne_zero_iff _ hinj).2 hi.ne_zero
    have haa : Polynomial.aeval t a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
    rw [map_mul, hv.mul hia haa] at hp
    have h1 := (Nn.aeval hv hnn i).resolve_left hia
    have h2 := (Nn.aeval hv hnn a).resolve_left haa
    by_cases hpi : 0 < v (Polynomial.aeval t i)
    · exact ⟨i, hi, hpi⟩
    · exact ih ha haa (by omega)

end KLOS.TrueMembers

end
