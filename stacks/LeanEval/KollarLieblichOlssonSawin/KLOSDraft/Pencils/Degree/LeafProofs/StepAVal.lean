module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7), part 2: discrete valuations on `K` restricted to `k(u)`

An abstract `DVal k K` is an integer valued "order function" on a field extension `K/k` which is
additive on products, ultrametric, and trivial on constants.  For `u ∈ K` transcendental over `k`
we compute `ord (Q(u))` for polynomials `Q`:
* if `ord u < 0`, then `ord (Q(u)) = deg Q · ord u`;
* if `ord u ≥ 0`, the polynomials with `ord (Q(u)) > 0` form a prime ideal `I` of `k[X]`; if
  `I = (P)`, then `ord (P^j Q'(u)) = j · ord (P(u))` for `P ∤ Q'`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.StepA

/-- A discrete valuation `ord : K → ℤ` on a field extension `K/k` that is trivial on `k`: multiplicative (as additive), ultrametric, and zero on nonzero constants. -/
structure DVal (k K : Type*) [Field k] [Field K] [Algebra k K] where
  ord : K → ℤ
  mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b
  add : ∀ a b : K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (ord a) (ord b) ≤ ord (a + b)
  const : ∀ c : k, c ≠ 0 → ord (algebraMap k K c) = 0

namespace DVal

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (v : DVal k K)

theorem ord_one : v.ord 1 = 0 := by
  have := v.mul 1 1 one_ne_zero one_ne_zero
  simp at this
  omega

theorem ord_inv {a : K} (ha : a ≠ 0) : v.ord a⁻¹ = - v.ord a := by
  have := v.mul a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, v.ord_one] at this
  omega

theorem ord_neg {a : K} (ha : a ≠ 0) : v.ord (-a) = v.ord a := by
  have h1 : v.ord (-1) = 0 := by
    have := v.mul (-1) (-1) (by simp) (by simp)
    simp [v.ord_one] at this
    omega
  have := v.mul (-1) a (by simp) ha
  simpa [h1] using this

theorem ord_pow {a : K} (ha : a ≠ 0) (n : ℕ) : v.ord (a ^ n) = n * v.ord a := by
  induction n with
  | zero => simp [v.ord_one]
  | succ n ih => rw [pow_succ, v.mul _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem ord_const_mul {c : k} (hc : c ≠ 0) {a : K} (ha : a ≠ 0) :
    v.ord (algebraMap k K c * a) = v.ord a := by
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 hc
  rw [v.mul _ _ hc' ha, v.const c hc, zero_add]

theorem ord_add_of_lt {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : v.ord a < v.ord b) :
    v.ord (a + b) = v.ord a := by
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, v.ord_neg hb] at h
    exact lt_irrefl _ h
  have h1 := v.add a b ha hb hab
  rw [min_eq_left h.le] at h1
  have h2 := v.add (a + b) (-b) hab (neg_ne_zero.2 hb) (by simpa using ha)
  rw [add_neg_cancel_right, v.ord_neg hb] at h2
  simp only [min_def] at h2
  split_ifs at h2 <;> omega

theorem ord_aeval_pole {u : K} (hu : Transcendental k u) (hneg : v.ord u < 0) :
    ∀ (n : ℕ) (Q : k[X]), Q.natDegree = n → Q ≠ 0 → v.ord (aeval u Q) = n * v.ord u := by
  have hinj := transcendental_iff_injective.1 hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (isAlgebraic_zero)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hQn hQ0
    have hdecomp := eraseLead_add_monomial_natDegree_leadingCoeff Q
    set c := Q.leadingCoeff with hc
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hQ0
    have hcu : algebraMap k K c * u ^ n ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).2 hc0) (pow_ne_zero _ hu0)
    have hcord : v.ord (algebraMap k K c * u ^ n) = n * v.ord u := by
      rw [v.ord_const_mul hc0 (pow_ne_zero _ hu0), v.ord_pow hu0]
    have hQeq : aeval u Q = aeval u Q.eraseLead + algebraMap k K c * u ^ n := by
      conv_lhs => rw [← hdecomp]
      rw [map_add, aeval_monomial, hQn]
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero Q with hlt | h0
    · by_cases hE : Q.eraseLead = 0
      · rw [hQeq, hE]; simpa using hcord
      · have hm := ih _ (hQn ▸ hlt) Q.eraseLead rfl hE
        have hE0 : aeval u Q.eraseLead ≠ 0 := fun h => hE (hinj (by simpa using h))
        have : v.ord (algebraMap k K c * u ^ n) < v.ord (aeval u Q.eraseLead) := by
          rw [hcord, hm]
          have : (Q.eraseLead.natDegree : ℤ) < n := by exact_mod_cast hQn ▸ hlt
          nlinarith
        rw [hQeq, add_comm, v.ord_add_of_lt hcu hE0 this, hcord]
    · rw [hQeq, h0]; simpa using hcord

/-- `a = 0` or `ord a ≥ 0`: the valuation ring (as a set). -/
def Nn (a : K) : Prop := a = 0 ∨ 0 ≤ v.ord a

theorem Nn.add {a b : K} (ha : v.Nn a) (hb : v.Nn b) : v.Nn (a + b) := by
  by_cases h0 : a + b = 0
  · exact Or.inl h0
  by_cases ha0 : a = 0
  · simpa [ha0] using hb
  by_cases hb0 : b = 0
  · simpa [hb0] using ha
  right
  have ha' : 0 ≤ v.ord a := ha.resolve_left ha0
  have hb' : 0 ≤ v.ord b := hb.resolve_left hb0
  have := v.add a b ha0 hb0 h0
  omega

theorem aeval_zero_or_nonneg {u : K} (hu0 : u ≠ 0) (hnn : 0 ≤ v.ord u) (Q : k[X]) :
    v.Nn (aeval u Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact DVal.Nn.add v hp hq
  | monomial n a =>
    rw [aeval_monomial]
    by_cases ha : a = 0
    · left; simp [ha]
    · right
      rw [v.ord_const_mul ha (pow_ne_zero _ hu0), v.ord_pow hu0]
      positivity

section Ideal

variable {u : K} (hu : Transcendental k u) (hnn : 0 ≤ v.ord u)
include hu hnn

/-- The prime ideal of polynomials `Q` with `ord (Q(u)) > 0` (when `ord u ≥ 0`). -/
def idealI : Ideal k[X] where
  carrier := {Q | Q = 0 ∨ 0 < v.ord (aeval u Q)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    have hinj := transcendental_iff_injective.1 hu
    by_cases ha0 : a = 0
    · simpa [ha0] using hb
    by_cases hb0 : b = 0
    · simpa [hb0] using ha
    by_cases hab : a + b = 0
    · exact Or.inl hab
    right
    have ha' : 0 < v.ord (aeval u a) := ha.resolve_left ha0
    have hb' : 0 < v.ord (aeval u b) := hb.resolve_left hb0
    have ha1 : aeval u a ≠ 0 := fun h => ha0 (hinj (by simpa using h))
    have hb1 : aeval u b ≠ 0 := fun h => hb0 (hinj (by simpa using h))
    have hab1 : aeval u (a + b) ≠ 0 := fun h => hab (hinj (by simpa using h))
    rw [map_add] at hab1 ⊢
    have := v.add _ _ ha1 hb1 hab1
    omega
  smul_mem' := by
    intro c x hx
    have hinj := transcendental_iff_injective.1 hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu (isAlgebraic_zero)
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hc0 : c = 0
    · simp [hc0]
    right
    have hx' : 0 < v.ord (aeval u x) := hx.resolve_left hx0
    have hx1 : aeval u x ≠ 0 := fun h => hx0 (hinj (by simpa using h))
    have hc1 : aeval u c ≠ 0 := fun h => hc0 (hinj (by simpa using h))
    have hcnn := (v.aeval_zero_or_nonneg hu0 hnn c).resolve_left hc1
    simp only [smul_eq_mul, map_mul]
    rw [v.mul _ _ hc1 hx1]
    omega

theorem mem_idealI {Q : k[X]} : Q ∈ idealI v hu hnn ↔ Q = 0 ∨ 0 < v.ord (aeval u Q) := Iff.rfl

theorem ord_aeval_of_not_mem_idealI {Q : k[X]} (hQ : Q ∉ idealI v hu hnn) :
    v.ord (aeval u Q) = 0 := by
  have hinj := transcendental_iff_injective.1 hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (isAlgebraic_zero)
  have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ Ideal.zero_mem _)
  have h1 : aeval u Q ≠ 0 := fun h => hQ0 (hinj (by simpa using h))
  have h2 := (v.aeval_zero_or_nonneg hu0 hnn Q).resolve_left h1
  rw [mem_idealI] at hQ
  push Not at hQ
  have := hQ.2
  omega

instance isPrime_idealI : (idealI v hu hnn).IsPrime where
  ne_top' := by
    intro h
    have : (1 : k[X]) ∈ idealI v hu hnn := h ▸ Submodule.mem_top
    rw [mem_idealI] at this
    simp [v.ord_one] at this
  mem_or_mem' := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    have ha := v.ord_aeval_of_not_mem_idealI hu hnn hcon.1
    have hb := v.ord_aeval_of_not_mem_idealI hu hnn hcon.2
    have hinj := transcendental_iff_injective.1 hu
    have ha0 : a ≠ 0 := fun h => hcon.1 (h ▸ Ideal.zero_mem _)
    have hb0 : b ≠ 0 := fun h => hcon.2 (h ▸ Ideal.zero_mem _)
    have ha1 : aeval u a ≠ 0 := fun h => ha0 (hinj (by simpa using h))
    have hb1 : aeval u b ≠ 0 := fun h => hb0 (hinj (by simpa using h))
    rw [mem_idealI, map_mul, v.mul _ _ ha1 hb1, ha, hb] at hab
    rcases hab with h | h
    · exact mul_ne_zero ha0 hb0 h
    · simp at h

end Ideal

section Rat

variable {u : K} (hu : Transcendental k u)
include hu

theorem aeval_ne_zero {Q : k[X]} (hQ : Q ≠ 0) : aeval u Q ≠ 0 := fun h =>
  hQ (transcendental_iff_injective.1 hu (by simpa using h))

theorem rat_ord_split {a : K} (ha0 : a ≠ 0) {Q1 Q2 : k[X]}
    (h : a = aeval u Q1 / aeval u Q2) :
    Q1 ≠ 0 ∧ Q2 ≠ 0 ∧ v.ord a + v.ord (aeval u Q2) = v.ord (aeval u Q1) := by
  have hQ2 : Q2 ≠ 0 := by
    rintro rfl
    apply ha0
    simp [h]
  have hQ1 : Q1 ≠ 0 := by
    rintro rfl
    apply ha0
    simp [h]
  refine ⟨hQ1, hQ2, ?_⟩
  have h2 : a * aeval u Q2 = aeval u Q1 := by
    rw [h]; field_simp [aeval_ne_zero hu hQ2]
  rw [← v.mul _ _ ha0 (aeval_ne_zero hu hQ2), h2]

theorem rat_ord_pole (hneg : v.ord u < 0) {a : K} (ha0 : a ≠ 0) {Q1 Q2 : k[X]}
    (h : a = aeval u Q1 / aeval u Q2) :
    v.ord a = ((Q1.natDegree : ℤ) - Q2.natDegree) * v.ord u := by
  obtain ⟨hQ1, hQ2, hs⟩ := v.rat_ord_split hu ha0 h
  rw [v.ord_aeval_pole hu hneg _ Q1 rfl hQ1, v.ord_aeval_pole hu hneg _ Q2 rfl hQ2] at hs
  linarith

end Rat

section Fin

variable {u : K} (hu : Transcendental k u) (hnn : 0 ≤ v.ord u)
include hu hnn

theorem ord_aeval_pow_mul {P Q' : k[X]} (hP : Irreducible P)
    (hI : idealI v hu hnn = Ideal.span {P})
    (hQ' : ¬ P ∣ Q') (j : ℕ) :
    v.ord (aeval u (P ^ j * Q')) = j * v.ord (aeval u P) := by
  have hQ'n : Q' ∉ idealI v hu hnn := by
    rw [hI, Ideal.mem_span_singleton]; exact hQ'
  have hQ'0 : Q' ≠ 0 := fun h => hQ' (h ▸ dvd_zero _)
  have hP0 : P ≠ 0 := hP.ne_zero
  rw [map_mul, map_pow, v.mul _ _ (pow_ne_zero _ (aeval_ne_zero hu hP0)) (aeval_ne_zero hu hQ'0),
    v.ord_pow (aeval_ne_zero hu hP0), v.ord_aeval_of_not_mem_idealI hu hnn hQ'n]
  ring

theorem exists_irreducible_generator (hne : idealI v hu hnn ≠ ⊥) :
    ∃ P : k[X], Irreducible P ∧ idealI v hu hnn = Ideal.span {P} := by
  haveI := isPrime_idealI v hu hnn
  haveI : (idealI v hu hnn).IsPrincipal := inferInstance
  refine ⟨Submodule.IsPrincipal.generator (idealI v hu hnn),
    (Submodule.IsPrincipal.prime_generator_of_isPrime _ hne).irreducible, ?_⟩
  exact (Ideal.span_singleton_generator _).symm

theorem ord_aeval_gen_pos {P : k[X]} (hP : Irreducible P)
    (hI : idealI v hu hnn = Ideal.span {P}) : 0 < v.ord (aeval u P) := by
  have : P ∈ idealI v hu hnn := by rw [hI]; exact Ideal.mem_span_singleton_self P
  rcases this with h | h
  · exact absurd h hP.ne_zero
  · exact h

theorem eq_bot_iff_ord_zero :
    idealI v hu hnn = ⊥ ↔ ∀ Q : k[X], Q ≠ 0 → v.ord (aeval u Q) = 0 := by
  constructor
  · intro h Q hQ
    exact v.ord_aeval_of_not_mem_idealI hu hnn (by rw [h]; simpa using hQ)
  · intro h
    rw [eq_bot_iff]
    intro Q hQ
    rcases hQ with h0 | h0
    · simp [h0]
    · by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have := h Q hQ0; omega

end Fin

section Fin2

variable {u : K} (hu : Transcendental k u)
include hu

/-- Valuations with the same prime ideal `(P)` have proportional orders on `k(u)`. -/
theorem exists_ord_rat_fin {P : k[X]} (hP : Irreducible P) {a : K} (ha0 : a ≠ 0) {Q1 Q2 : k[X]}
    (h : a = aeval u Q1 / aeval u Q2) :
    ∃ j : ℤ, ∀ (w : DVal k K) (hwnn : 0 ≤ w.ord u)
      (hw : idealI w hu hwnn = Ideal.span {P}), w.ord a = j * w.ord (aeval u P) := by
  have hQ1 : Q1 ≠ 0 := by rintro rfl; apply ha0; simp [h]
  have hQ2 : Q2 ≠ 0 := by rintro rfl; apply ha0; simp [h]
  obtain ⟨j1, Q1', hn1, e1⟩ := WfDvdMonoid.max_power_factor hQ1 hP
  obtain ⟨j2, Q2', hn2, e2⟩ := WfDvdMonoid.max_power_factor hQ2 hP
  refine ⟨(j1 : ℤ) - j2, fun w hwnn hw => ?_⟩
  obtain ⟨-, -, hs⟩ := w.rat_ord_split hu ha0 h
  rw [e1, e2, w.ord_aeval_pow_mul hu hwnn hP hw hn1, w.ord_aeval_pow_mul hu hwnn hP hw hn2] at hs
  linarith

end Fin2


end DVal

end KLOS.StepA

end
