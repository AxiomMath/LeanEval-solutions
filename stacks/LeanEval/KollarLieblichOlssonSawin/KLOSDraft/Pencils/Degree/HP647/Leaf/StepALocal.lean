module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepAVal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepABasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing

set_option maxSynthPendingDepth 3

/-!
# Step A, local algebra at a point `x`

* `mem_locRing_iff_forall_ord`: `w ∈ 𝒪_{X,x}` iff `ord_y w ≥ 0` for all codimension-one `y ∋ x`
  (algebraic Hartogs on the normal local ring);
* `sum_ne_one`: a `𝒪_{X,x}`-linear combination of non-units of `𝒪_{X,x}` is never `1`;
* `eq_const_of_mem_pairBase`: if `x ∈ Z(s) ∩ Z(t)` then `k(t/s) ∩ 𝒪_{X,x} = k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial KLOS

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The local ring of `X` at `x`, viewed as a subring of the function field of `X`. -/
abbrev locRing' (x : X) : Subring X.functionField := KLOS.FibresB.locRing x

theorem mem_locRing_iff_forall_ord (x : X) {w : X.functionField} (hw : w ≠ 0) :
    w ∈ locRing' x ↔ ∀ y : CodimOne X, x ∈ closure {y.1} → 0 ≤ X.ord w y.1 := by
  constructor
  · rintro ⟨c, rfl⟩ y hy
    have h : y.1 ⤳ x := specializes_iff_mem_closure.2 hy
    have e := Scheme.algebraMap_stalkSpecializes h c
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hw).1 ⟨_, e⟩
  · intro h
    exact Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord x hw
      (fun y hy hyz => h ⟨y, hy⟩ (specializes_iff_mem_closure.1 hyz))

theorem sum_ne_one {ι : Type*} (S : Finset ι) (z c : ι → X.functionField) (x : X)
    (hz : ∀ i ∈ S, z i ∈ locRing' x ∧ (z i)⁻¹ ∉ locRing' x) (hc : ∀ i ∈ S, c i ∈ locRing' x) :
    ∑ i ∈ S, c i * z i ≠ 1 := by
  intro h
  have hr : ∀ i ∈ S, ∃ r : X.presheaf.stalk x, algebraMap _ X.functionField r = z i :=
    fun i hi => RingHom.mem_range.1 (hz i hi).1
  have hd : ∀ i ∈ S, ∃ r : X.presheaf.stalk x, algebraMap _ X.functionField r = c i :=
    fun i hi => RingHom.mem_range.1 (hc i hi)
  choose! r hr using hr
  choose! d hd using hd
  have hmax : ∀ i ∈ S, r i ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro i hi
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    apply (hz i hi).2
    refine ⟨v, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← hr i hi, ← map_mul, hv, map_one]
  have hsum : ∑ i ∈ S, d i * r i ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (hmax i hi)
  have h2 : algebraMap _ X.functionField (∑ i ∈ S, d i * r i) = 1 := by
    rw [map_sum, ← h]
    exact Finset.sum_congr rfl fun i hi => by rw [map_mul, hd i hi, hr i hi]
  have h1 : (∑ i ∈ S, d i * r i) = 1 :=
    KLOS.algebraMap_stalk_injective x (by rw [h2, map_one])
  rw [h1] at hsum
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hsum isUnit_one)

section Pair

variable {k : Type u} [Field k] [Algebra k X.functionField]

/-- The order function of a codimension-one point as a `DVal`. -/
def dvalAt' (hκ : IsConstantField X k) (y : CodimOne X) : KLOS.StepA.DVal k X.functionField where
  ord a := X.ord a y.1
  mul a b ha hb := Scheme.ord_mul ha hb
  add a b ha hb hab := by
    haveI := AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
    exact Scheme.ord_add hab
  const c hc := ord_algebraMap_eq_zero k hκ hc y.1

theorem ord_div {s t : X.functionField} (hs0 : s ≠ 0) (ht0 : t ≠ 0) (y : X) :
    X.ord (t / s) y = X.ord t y - X.ord s y := by
  rw [div_eq_mul_inv, Scheme.ord_mul ht0 (inv_ne_zero hs0), KLOS.ord_inv hs0]
  ring

theorem const_mem_locRing (hκ : IsConstantField X k) (c : k) (x : X) :
    algebraMap k X.functionField c ∈ locRing' x := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap k X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 hc
  rw [mem_locRing_iff_forall_ord x h0]
  intro y _
  rw [ord_algebraMap_eq_zero k hκ hc]

section
variable (hκ : IsConstantField X k) {E : Div X} {s t : X.functionField}
  (hs : s ∈ L k E) (ht : t ∈ L k E) (hs0 : s ≠ 0) (ht0 : t ≠ 0)
  (hm : ∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y))
include hκ hs ht hs0 ht0 hm

theorem Ds_nonneg (y : CodimOne X) : 0 ≤ X.ord s y.1 + E y := by
  rcases (mem_L k hκ).1 hs with h | h
  · exact absurd h hs0
  · exact h y

theorem Dt_nonneg (y : CodimOne X) : 0 ≤ X.ord t y.1 + E y := by
  rcases (mem_L k hκ).1 ht with h | h
  · exact absurd h ht0
  · exact h y

theorem case_nonneg (y : CodimOne X) (hu : 0 ≤ X.ord (t / s) y.1) :
    X.ord s y.1 + E y = 0 := by
  have h1 := Ds_nonneg hκ hs ht hs0 ht0 hm y
  have h2 := Dt_nonneg hκ hs ht hs0 ht0 hm y
  have h3 := hm y
  rw [ord_div hs0 ht0] at hu
  simp only [divisorOf] at h3
  omega

theorem case_neg (y : CodimOne X) (hu : X.ord (t / s) y.1 < 0) :
    X.ord t y.1 + E y = 0 ∧ 0 < X.ord s y.1 + E y := by
  have h1 := Ds_nonneg hκ hs ht hs0 ht0 hm y
  have h2 := Dt_nonneg hκ hs ht hs0 ht0 hm y
  have h3 := hm y
  rw [ord_div hs0 ht0] at hu
  simp only [divisorOf] at h3
  omega

theorem form_ord (hu : Transcendental k (t / s)) (n : ℕ) (R : k[X]) (hR : R ≠ 0)
    (hdeg : R.natDegree ≤ n) (y : CodimOne X) :
    0 ≤ X.ord (s ^ n * aeval (t / s) R) y.1 + n * E y ∧
    (0 ≤ X.ord (t / s) y.1 →
      X.ord (s ^ n * aeval (t / s) R) y.1 + n * E y = X.ord (aeval (t / s) R) y.1 ∧
        0 ≤ X.ord (aeval (t / s) R) y.1) ∧
    (X.ord (t / s) y.1 < 0 →
      X.ord (s ^ n * aeval (t / s) R) y.1 + n * E y
        = ((n : ℤ) - R.natDegree) * (X.ord s y.1 + E y) ∧ 0 < X.ord s y.1 + E y ∧
      X.ord (aeval (t / s) R) y.1 = - (R.natDegree * (X.ord s y.1 + E y))) := by
  have hinj := transcendental_iff_injective.1 hu
  have hR0 : aeval (t / s) R ≠ 0 := fun h => hR (hinj (by simpa using h))
  have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
  have hmul : X.ord (s ^ n * aeval (t / s) R) y.1 = n * X.ord s y.1 + X.ord (aeval (t / s) R) y.1 := by
    rw [Scheme.ord_mul (pow_ne_zero _ hs0) hR0]
    have := (dvalAt' hκ y).ord_pow hs0 n
    simp only [dvalAt', ] at this
    rw [this]
  have hcase := fun hh => case_neg hκ hs ht hs0 ht0 hm y hh
  rcases le_or_gt 0 (X.ord (t / s) y.1) with hnn | hneg
  · have hDs := case_nonneg hκ hs ht hs0 ht0 hm y hnn
    have hnn' : 0 ≤ X.ord (aeval (t / s) R) y.1 := by
      rcases (dvalAt' hκ y).aeval_zero_or_nonneg hu0 hnn R with h | h
      · exact absurd h hR0
      · exact h
    refine ⟨?_, fun _ => ⟨?_, hnn'⟩, fun h => absurd h (not_lt.2 hnn)⟩
    · rw [hmul]; nlinarith
    · rw [hmul]; nlinarith
  · obtain ⟨hDt, hDs⟩ := hcase hneg
    have hord := ord_div hs0 ht0 y.1
    have hp := (dvalAt' hκ y).ord_aeval_pole hu hneg R.natDegree R rfl hR
    simp only [dvalAt'] at hp
    have hu' : X.ord (t / s) y.1 = - X.ord s y.1 - E y := by rw [hord]; omega
    have key : X.ord (s ^ n * aeval (t / s) R) y.1 + n * E y
        = ((n : ℤ) - R.natDegree) * (X.ord s y.1 + E y) := by
      rw [hmul, hp, hu']; ring
    refine ⟨?_, fun h => absurd h (not_le.2 hneg), fun _ => ⟨key, hDs, ?_⟩⟩
    · rw [key]
      have : (R.natDegree : ℤ) ≤ n := by exact_mod_cast hdeg
      nlinarith
    · rw [hp, hu']; ring

end

end Pair

section Key

variable {k : Type u} [Field k] [Algebra k X.functionField]

theorem pos_pair_false (v : KLOS.StepA.DVal k X.functionField) {a b : X.functionField}
    (hab : a + b = 1) (ha : a = 0 ∨ (a ≠ 0 ∧ 0 < v.ord a)) (hb : b = 0 ∨ (b ≠ 0 ∧ 0 < v.ord b)) :
    False := by
  have h1 := v.ord_one
  rcases ha with rfl | ⟨ha0, ha⟩
  · rcases hb with rfl | ⟨hb0, hb⟩
    · simp at hab
    · rw [zero_add] at hab; subst hab; omega
  · rcases hb with rfl | ⟨hb0, hb⟩
    · rw [add_zero] at hab; subst hab; omega
    · have := v.add a b ha0 hb0 (by rw [hab]; exact one_ne_zero)
      rw [hab] at this
      omega

theorem ord_pow' {g : X.functionField} (hg : g ≠ 0) (n : ℕ) {x : X} :
    X.ord (g ^ n) x = n * X.ord g x := by
  induction n with
  | zero => simp [KLOS.ord_one]
  | succ k ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero k hg) hg, ih]; push_cast; ring

theorem ord_zj {w : X.functionField} (hw0 : w ≠ 0) {s t : X.functionField} (hs0 : s ≠ 0)
    (ht0 : t ≠ 0) (E : Div X) (y : CodimOne X) (n j m : ℕ) (hn : n = j + m)
    (hwy : X.ord w y.1 + n * E y = 0) :
    X.ord (t ^ j * s ^ m / w) y.1 =
      j * (X.ord t y.1 + E y) + m * (X.ord s y.1 + E y) := by
  have hnum : t ^ j * s ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hs0)
  rw [ord_div hw0 hnum, Scheme.ord_mul (pow_ne_zero _ ht0) (pow_ne_zero _ hs0),
    ord_pow' ht0, ord_pow' hs0]
  have : (n : ℤ) = j + m := by exact_mod_cast hn
  rw [this] at hwy
  linarith

theorem prod_pos (v : KLOS.StepA.DVal k X.functionField) {c d : X.functionField}
    (hc : c = 0 ∨ 0 ≤ v.ord c) (hd : d ≠ 0) (hdp : 0 < v.ord d) :
    c * d = 0 ∨ (c * d ≠ 0 ∧ 0 < v.ord (c * d)) := by
  by_cases hc0 : c = 0
  · left; simp [hc0]
  · right
    have := v.mul c d hc0 hd
    exact ⟨mul_ne_zero hc0 hd, by have := hc.resolve_left hc0; omega⟩

theorem eq_const_aux (hκ : IsConstantField X k) {E : Div X} {s t : X.functionField}
    (hs : s ∈ L k E) (ht : t ∈ L k E) (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hm : ∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y))
    (hu : Transcendental k (t / s)) {x : X} {y1 y2 : CodimOne X}
    (hy1 : x ∈ closure {y1.1}) (hy2 : x ∈ closure {y2.1})
    (h1 : 0 < X.ord s y1.1 + E y1) (h2 : 0 < X.ord t y2.1 + E y2)
    {P Q : k[X]} (hPQ : IsCoprime P Q) (hQ0 : aeval (t / s) Q ≠ 0)
    (hgx : aeval (t / s) P / aeval (t / s) Q ∈ locRing' x) :
    aeval (t / s) P / aeval (t / s) Q ∈ Set.range (algebraMap k X.functionField) := by
  have hinj := transcendental_iff_injective.1 hu
  have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
  by_cases hP0 : P = 0
  · subst hP0; exact ⟨0, by simp⟩
  have hPu0 : aeval (t / s) P ≠ 0 := fun h => hP0 (hinj (by simpa using h))
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  by_contra hnc
  have hn1 : 1 ≤ max P.natDegree Q.natDegree := by
    by_contra h
    have hP : P.natDegree = 0 := by omega
    have hQd : Q.natDegree = 0 := by omega
    apply hnc
    rw [eq_C_of_natDegree_eq_zero hP, eq_C_of_natDegree_eq_zero hQd]
    simp only [aeval_C]
    exact ⟨P.coeff 0 / Q.coeff 0, by simp [map_div₀]⟩
  generalize hnn : max P.natDegree Q.natDegree = n at hn1
  have hPn : P.natDegree ≤ n := hnn ▸ le_max_left _ _
  have hQn : Q.natDegree ≤ n := hnn ▸ le_max_right _ _
  have hg0 : aeval (t / s) P / aeval (t / s) Q ≠ 0 := div_ne_zero hPu0 hQ0
  have DQ0 : ∀ y : CodimOne X, x ∈ closure {y.1} →
      X.ord (s ^ n * aeval (t / s) Q) y.1 + n * E y = 0 := by
    intro y hy
    have hog := (mem_locRing_iff_forall_ord x hg0).1 hgx y hy
    rw [ord_div hQ0 hPu0] at hog
    obtain ⟨a1, a2, a3⟩ := form_ord hκ hs ht hs0 ht0 hm hu n P hP0 hPn y
    obtain ⟨b1, b2, b3⟩ := form_ord hκ hs ht hs0 ht0 hm hu n Q hQ hQn y
    rcases le_or_gt 0 (X.ord (t / s) y.1) with hnn' | hneg
    · obtain ⟨eP, nP⟩ := a2 hnn'
      obtain ⟨eQ, nQ⟩ := b2 hnn'
      by_contra hne
      have hQp : 0 < X.ord (aeval (t / s) Q) y.1 := by omega
      have hPp : 0 < X.ord (aeval (t / s) P) y.1 := by omega
      obtain ⟨α, β, hαβ⟩ := hPQ
      refine pos_pair_false (dvalAt' hκ y) (a := aeval (t / s) α * aeval (t / s) P)
        (b := aeval (t / s) β * aeval (t / s) Q)
        (by rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]) ?_ ?_
      · exact prod_pos (dvalAt' hκ y) ((dvalAt' hκ y).aeval_zero_or_nonneg hu0 hnn' α) hPu0 hPp
      · exact prod_pos (dvalAt' hκ y) ((dvalAt' hκ y).aeval_zero_or_nonneg hu0 hnn' β) hQ0 hQp
    · obtain ⟨c1, c2, c3⟩ := a3 hneg
      obtain ⟨d1, d2, d3⟩ := b3 hneg
      have hdeg : P.natDegree ≤ Q.natDegree := by
        by_contra h
        push Not at h
        have : (0 : ℤ) < ((P.natDegree : ℤ) - Q.natDegree) * (X.ord s y.1 + E y) :=
          mul_pos (by omega) d2
        nlinarith
      have hnQ : n = Q.natDegree := by rw [← hnn]; exact max_eq_right hdeg
      rw [d1, hnQ]; ring
  set w := s ^ n * aeval (t / s) Q with hw
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hs0) hQ0
  have hsum : ∑ j ∈ Finset.range (n + 1),
      algebraMap k X.functionField (Q.coeff j) * (t ^ j * s ^ (n - j) / w) = 1 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_eq_one_iff_eq hw0, hw,
      aeval_eq_sum_range' (by omega : Q.natDegree < n + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have e : s ^ n = s ^ j * s ^ (n - j) := by rw [← pow_add]; congr 1; omega
    rw [Algebra.smul_def, e, div_pow]
    field_simp
  refine sum_ne_one (Finset.range (n + 1)) (fun j => t ^ j * s ^ (n - j) / w)
    (fun j => algebraMap k X.functionField (Q.coeff j)) x ?_ ?_ hsum
  · intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have hz0 : t ^ j * s ^ (n - j) / w ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hs0)) hw0
    refine ⟨?_, ?_⟩
    · rw [mem_locRing_iff_forall_ord x hz0]
      intro y hy
      rw [ord_zj hw0 hs0 ht0 E y n j (n - j) (by omega) (DQ0 y hy)]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Dt_nonneg hκ hs ht hs0 ht0 hm y))
        (mul_nonneg (Nat.cast_nonneg _) (Ds_nonneg hκ hs ht hs0 ht0 hm y))
    · intro hinv
      by_cases hj0 : j = 0
      · have := (mem_locRing_iff_forall_ord x (inv_ne_zero hz0)).1 hinv y1 hy1
        rw [KLOS.ord_inv hz0, ord_zj hw0 hs0 ht0 E y1 n j (n - j) (by omega) (DQ0 y1 hy1)] at this
        subst hj0
        have hp : (0 : ℤ) < ((n - 0 : ℕ) : ℤ) * (X.ord s y1.1 + E y1) :=
          mul_pos (by exact_mod_cast (by omega : 0 < n - 0)) h1
        simp only [Nat.cast_zero, zero_mul, zero_add] at this hp
        linarith
      · have := (mem_locRing_iff_forall_ord x (inv_ne_zero hz0)).1 hinv y2 hy2
        rw [KLOS.ord_inv hz0, ord_zj hw0 hs0 ht0 E y2 n j (n - j) (by omega) (DQ0 y2 hy2)] at this
        have hp : (0 : ℤ) < (j : ℤ) * (X.ord t y2.1 + E y2) :=
          mul_pos (by exact_mod_cast (by omega : 0 < j)) h2
        have hq := mul_nonneg (Nat.cast_nonneg (n - j) : (0 : ℤ) ≤ ((n - j : ℕ) : ℤ))
          (Ds_nonneg hκ hs ht hs0 ht0 hm y2)
        linarith
  · intro j _
    exact const_mem_locRing hκ _ x

theorem ne_zero_of_pair {E : Div X} {s t : X.functionField} (hst : IsPair k E s t) :
    s ≠ 0 ∧ t ≠ 0 := by
  constructor
  · have := hst.li.ne_zero 0; simpa using this
  · have := hst.li.ne_zero 1; simpa using this

theorem exists_mem_supp {E : Div X} {s : X.functionField} (hκ : IsConstantField X k)
    (hs : s ∈ L k E) (hs0 : s ≠ 0) {x : X} (hx : x ∈ (divisorOf s + E).supp) :
    ∃ y : CodimOne X, x ∈ closure {y.1} ∧ 0 < X.ord s y.1 + E y := by
  obtain ⟨y, hy, hxy⟩ := (KLOS.mem_supp_iff _ _).1 hx
  refine ⟨y, hxy, ?_⟩
  have h := ((mem_L k hκ).1 hs).resolve_left hs0 y
  have : (divisorOf s + E) y = X.ord s y.1 + E y := rfl
  omega

theorem eq_const_of_mem_pairBase (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : IsPair k E s t) {x : X}
    (hx : x ∈ pairBase E s t) {g : X.functionField} (hg : g ∈ pairField (k := k) s t)
    (hgx : g ∈ locRing' x) : g ∈ Set.range (algebraMap k X.functionField) := by
  obtain ⟨hs0, ht0⟩ := ne_zero_of_pair hst
  have hu := KLOS.StepA.transcendental_div hk hst.li
  obtain ⟨y1, hy1, h1⟩ := exists_mem_supp hκ hst.mem_s hs0 hx.1
  obtain ⟨y2, hy2, h2⟩ := exists_mem_supp hκ hst.mem_t ht0 hx.2
  obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff k g).1 hg
  by_cases hq : aeval (t / s) q = 0
  · exact ⟨0, by rw [hrq, hq]; simp⟩
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hd0 : GCDMonoid.gcd r q ≠ 0 := gcd_ne_zero_of_right hq0
  have hcop := isCoprime_div_gcd_div_gcd (p := r) hq0
  have hr : GCDMonoid.gcd r q * (r / GCDMonoid.gcd r q) = r :=
    EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_left r q)
  have hq' : GCDMonoid.gcd r q * (q / GCDMonoid.gcd r q) = q :=
    EuclideanDomain.mul_div_cancel' hd0 (gcd_dvd_right r q)
  have hq1 := hq
  rw [← hq', map_mul] at hq1
  obtain ⟨hdq, hQ⟩ := mul_ne_zero_iff.1 hq1
  have hgeq : g = aeval (t / s) (r / GCDMonoid.gcd r q) / aeval (t / s) (q / GCDMonoid.gcd r q) := by
    have e1 : aeval (t / s) r = aeval (t / s) (GCDMonoid.gcd r q) *
        aeval (t / s) (r / GCDMonoid.gcd r q) := by rw [← map_mul, hr]
    have e2 : aeval (t / s) q = aeval (t / s) (GCDMonoid.gcd r q) *
        aeval (t / s) (q / GCDMonoid.gcd r q) := by rw [← map_mul, hq']
    rw [hrq, e1, e2]
    exact mul_div_mul_left _ _ hdq
  rw [hgeq] at hgx ⊢
  exact eq_const_aux hκ hst.mem_s hst.mem_t hs0 ht0 hst.mobile hu hy1 hy2 h1 h2 hcop hQ hgx

theorem pairBase_subset_pencilBase (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : IsPair k E s t) :
    pairBase E s t ⊆ pencilBase (pairField (k := k) s t) := by
  intro x hx
  refine Set.mem_iInter₂.2 fun y _ => ?_
  intro a ha
  obtain ⟨c, hc⟩ := eq_const_of_mem_pairBase hκ hk hst hx ha.1 ha.2
  have hF : a ∈ (pairField (k := k) s t).toSubalgebra.toSubring := ha.1
  refine ⟨hF, ?_⟩
  rw [← hc]
  exact const_mem_locRing hκ c y.1

theorem not_mem_pencilBase (F : IntermediateField k X.functionField) {x : X}
    {w : X.functionField} (hwF : w ∈ F) (hw0 : w ≠ 0) (hwx : w ∈ locRing' x)
    (y0 : CodimOne X) (hy0 : X.ord w y0.1 < 0) : x ∉ pencilBase F := by
  intro hx
  have hvert : IsVertical F y0 := by
    intro h
    have : w ∈ pencilRing F y0.1 := by rw [h]; exact hwF
    exact absurd ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y0.2 hw0).1 this.2)
      (not_le.2 hy0)
  have hxy := Set.mem_iInter₂.1 hx y0 hvert
  have hw : w ∈ pencilRing F y0.1 := hxy ⟨hwF, hwx⟩
  exact absurd ((Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y0.2 hw0).1 hw.2)
    (not_le.2 hy0)

theorem exists_pos_of_transcendental (hκ : IsConstantField X k) {E : Div X} {a b : X.functionField}
    (ha : a ∈ L k E) (hb : b ∈ L k E) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hu : Transcendental k (b / a)) : ∃ y : CodimOne X, 0 < X.ord a y.1 + E y := by
  by_contra hcon
  push Not at hcon
  have hd : Div.IsEffective (divisorOf (b / a)) := by
    intro y
    have h1 := ((mem_L k hκ).1 ha).resolve_left ha0 y
    have h2 := ((mem_L k hκ).1 hb).resolve_left hb0 y
    have h3 := hcon y
    have : (divisorOf (b / a)) y = X.ord b y.1 - X.ord a y.1 := ord_div ha0 hb0 y.1
    have h4 : (divisorOf a + E) y = X.ord a y.1 + E y := rfl
    have h5 : (divisorOf b + E) y = X.ord b y.1 + E y := rfl
    omega
  obtain ⟨c, hc⟩ := (hκ _).1 (Or.inl hd)
  exact hu (hc ▸ isAlgebraic_algebraMap c)

theorem pencilBase_subset_pairBase (hκ : IsConstantField X k)
    (hk : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    {E : Div X} {s t : X.functionField} (hst : IsPair k E s t) :
    pencilBase (pairField (k := k) s t) ⊆ pairBase E s t := by
  intro x hx
  by_contra hnot
  obtain ⟨hs0, ht0⟩ := ne_zero_of_pair hst
  have hu := KLOS.StepA.transcendental_div hk hst.li
  have hm := hst.mobile
  have huF : t / s ∈ pairField (k := k) s t := IntermediateField.subset_adjoin k _ rfl
  have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
  by_cases hxs : x ∈ (divisorOf s + E).supp
  · have hxt : x ∉ (divisorOf t + E).supp := fun h => hnot ⟨hxs, h⟩
    -- w = s / t
    have hv0 : s / t ≠ 0 := div_ne_zero hs0 ht0
    have hvF : s / t ∈ pairField (k := k) s t := by
      rw [← inv_div]; exact inv_mem huF
    have hvx : s / t ∈ locRing' x := by
      rw [mem_locRing_iff_forall_ord x hv0]
      intro y hy
      rw [ord_div ht0 hs0]
      have hDt : X.ord t y.1 + E y = 0 := by
        by_contra hne
        exact hxt ((KLOS.mem_supp_iff _ _).2 ⟨y, hne, hy⟩)
      have := Ds_nonneg hκ hst.mem_s hst.mem_t hs0 ht0 hm y
      omega
    obtain ⟨y0, hy0⟩ := exists_pos_of_transcendental hκ hst.mem_t hst.mem_s ht0 hs0
      (by
        intro hal
        apply hu
        have := hal.inv
        simpa [inv_div] using this)
    have hDs : X.ord s y0.1 + E y0 = 0 := by
      have h1 := Ds_nonneg hκ hst.mem_s hst.mem_t hs0 ht0 hm y0
      have h3 := hm y0
      simp only [divisorOf] at h3
      omega
    refine not_mem_pencilBase _ hvF hv0 hvx y0 ?_ hx
    rw [ord_div ht0 hs0]
    omega
  · have hu0 : t / s ≠ 0 := div_ne_zero ht0 hs0
    have hux : t / s ∈ locRing' x := by
      rw [mem_locRing_iff_forall_ord x hu0]
      intro y hy
      rw [ord_div hs0 ht0]
      have hDs : X.ord s y.1 + E y = 0 := by
        by_contra hne
        exact hxs ((KLOS.mem_supp_iff _ _).2 ⟨y, hne, hy⟩)
      have := Dt_nonneg hκ hst.mem_s hst.mem_t hs0 ht0 hm y
      omega
    obtain ⟨y0, hy0⟩ := exists_pos_of_transcendental hκ hst.mem_s hst.mem_t hs0 ht0 hu
    have hDt : X.ord t y0.1 + E y0 = 0 := by
      have h1 := Dt_nonneg hκ hst.mem_s hst.mem_t hs0 ht0 hm y0
      have h3 := hm y0
      simp only [divisorOf] at h3
      omega
    refine not_mem_pencilBase _ huF hu0 hux y0 ?_ hx
    rw [ord_div hs0 ht0]
    omega

end Key

end KLOS.HP647.Leaf

end
