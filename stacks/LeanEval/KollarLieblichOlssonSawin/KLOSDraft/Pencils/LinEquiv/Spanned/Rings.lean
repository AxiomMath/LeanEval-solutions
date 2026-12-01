module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Assembly657.Bridges
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Members
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# The rings `k(g) ∩ 𝒪_{X,y}` for a nonconstant `g ∈ K(X)` (book 6.5.7 (b), cluster P-lin)

For `g` transcendental over `k` and a prime divisor `y` with `ord_y g > 0` the ring
`k(g) ∩ 𝒪_{X,y}` is `k[g]_{(g)}`, independent of `y`. All statements are for an arbitrary
`k`-algebra structure on `K(X)` for which nonzero constants have order `0` (`ConstOrd`); the
structure coming from `f : X ⟶ Spec k` has this property (`constOrd_functionFieldAlgebra`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]

/-- Nonzero constants have order `0` everywhere. -/
def ConstOrd (X : Scheme.{u}) (k : Type u) [Field k] [IsIntegral X] [IsLocallyNoetherian X]
    [Algebra k X.functionField] : Prop :=
  ∀ c : k, c ≠ 0 → ∀ x : X, X.ord (algebraMap k X.functionField c) x = 0

theorem constOrd_functionFieldAlgebra (f : X ⟶ Spec (.of k)) :
    @ConstOrd X k _ _ _ (functionFieldAlgebra f) := by
  letI := functionFieldAlgebra f
  intro c hc x
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  by_cases hx : coheight x = 1
  · have hu : IsUnit (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) := by
      refine IsUnit.map _ (IsUnit.map _ (Ne.isUnit hc))
    exact Scheme.ord_of_isUnit hu (x := x) trivial
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hx _


section Valuation

variable [Algebra k X.functionField] [IsNormal X]

theorem ord_pow {g : X.functionField} (hg : g ≠ 0) (n : ℕ) (x : X) :
    X.ord (g ^ n) x = n * X.ord g x := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hg) hg, ih]
    push_cast; ring

theorem algebraMap_mem_range (hc : ConstOrd X k) {y : X} (hy : coheight y = 1) (c : k) :
    algebraMap k X.functionField c ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · have hne : algebraMap k X.functionField c ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 hc0
    exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hne).2 (by rw [hc c hc0]) 

theorem aeval_mem_range (hc : ConstOrd X k) {y : X} (hy : coheight y = 1) {g : X.functionField}
    (hg : g ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range) (q : k[X]) :
    aeval g q ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (algebraMap_mem_range hc hy a) (pow_mem hg n)

theorem aeval_ne_zero {g : X.functionField} (hg : Transcendental k g) {q : k[X]} (hq : q ≠ 0) :
    aeval g q ≠ 0 := fun h => hg ⟨q, hq, h⟩

/-- Order of `q(g)` when `q(0) ≠ 0` and `ord_y g > 0`: it is a unit at `y`. -/
theorem ord_aeval_of_coeff_ne_zero (hc : ConstOrd X k) {y : X} (hy : coheight y = 1)
    {g : X.functionField} (hg : Transcendental k g) (hgy : 0 < X.ord g y) {q : k[X]}
    (hq : q.coeff 0 ≠ 0) : X.ord (aeval g q) y = 0 := by
  haveI := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk hy
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  set c := q.coeff 0 with hcdef
  set w := aeval g (divX q) with hw
  have hz : aeval g q = algebraMap k X.functionField c + g * w := by
    have h1 := congrArg (aeval g) (divX_mul_X_add q)
    rw [map_add, map_mul, aeval_X, aeval_C] at h1
    linear_combination (-1 : X.functionField) * h1
  have hc0 : algebraMap k X.functionField c ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k X.functionField).injective).2 hq
  have hzne : aeval g q ≠ 0 := aeval_ne_zero hg hq0
  have hgO : g ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range :=
    (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hg0).2 hgy.le
  have hzO := aeval_mem_range hc hy hgO q
  have hz0 : 0 ≤ X.ord (aeval g q) y := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hzne).1 hzO
  by_cases hw0 : w = 0
  · rw [hz, hw0, mul_zero, add_zero]; exact hc c hq y
  have hwO : w ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range :=
    aeval_mem_range hc hy hgO _
  have hw1 : 0 ≤ X.ord w y := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hw0).1 hwO
  have hgw : 1 ≤ X.ord (g * w) y := by
    rw [Scheme.ord_mul hg0 hw0]; omega
  have hgw0 : g * w ≠ 0 := mul_ne_zero hg0 hw0
  by_contra hne
  have hpos : 1 ≤ X.ord (aeval g q) y := by omega
  have hneg : X.ord (-(g * w)) y = X.ord (g * w) y := by
    have hm1 : (-1 : X.functionField) ≠ 0 := by simp
    have h1 : X.ord (-1 : X.functionField) y = 0 := by
      have := hc (-1) (by simp) y
      simpa using this
    rw [show -(g * w) = (-1) * (g * w) by ring, Scheme.ord_mul hm1 hgw0, h1, zero_add]
  have hsum : aeval g q + -(g * w) = algebraMap k X.functionField c := by rw [hz]; ring
  have hmin := Scheme.ord_add (x := y) (f := aeval g q) (g := -(g * w)) (by rw [hsum]; exact hc0)
  rw [hsum, hc c hq y, hneg] at hmin
  have := le_min hpos hgw
  omega

theorem ord_aeval (hc : ConstOrd X k) {y : X} (hy : coheight y = 1)
    {g : X.functionField} (hg : Transcendental k g) (hgy : 0 < X.ord g y) {p : k[X]} (hp : p ≠ 0) :
    X.ord (aeval g p) y = (p.rootMultiplicity 0 : ℤ) * X.ord g y := by
  obtain ⟨q, hpq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hX : (Polynomial.X - C (0 : k)) = Polynomial.X := by simp
  rw [hX] at hpq hnd
  have hq : q.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.2 h)
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  conv_lhs => rw [hpq]
  rw [map_mul, map_pow, aeval_X, Scheme.ord_mul (pow_ne_zero _ hg0) (aeval_ne_zero hg hq0),
    ord_pow hg0, ord_aeval_of_coeff_ne_zero hc hy hg hgy hq, add_zero]

/-- Every `r ∈ k(g)` has order `m · ord g` at every `y` with `ord_y g > 0`, with `m` independent
of `y`. -/
theorem exists_ord_eq_mul (hc : ConstOrd X k) {g : X.functionField} (hg : Transcendental k g)
    {r : X.functionField} (hr : r ∈ IntermediateField.adjoin k {g}) (hr0 : r ≠ 0) :
    ∃ m : ℤ, ∀ y : X, coheight y = 1 → 0 < X.ord g y → X.ord r y = m * X.ord g y := by
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k r).1 hr
  have hq0 : q ≠ 0 := by
    rintro rfl; apply hr0; simp [hpq]
  have hp0 : p ≠ 0 := by
    rintro rfl; apply hr0; simp [hpq]
  refine ⟨(p.rootMultiplicity 0 : ℤ) - q.rootMultiplicity 0, fun y hy hgy => ?_⟩
  rw [hpq, div_eq_mul_inv, Scheme.ord_mul (aeval_ne_zero hg hp0) (inv_ne_zero (aeval_ne_zero hg hq0)),
    ord_inv (aeval_ne_zero hg hq0), ord_aeval hc hy hg hgy hp0, ord_aeval hc hy hg hgy hq0]
  ring

theorem mem_pencilRing_iff {F : IntermediateField k X.functionField} {x : X}
    {r : X.functionField} :
    r ∈ pencilRing F x ↔ r ∈ F ∧ r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  simp [pencilRing, Subring.mem_inf]

/-- **Claim A.** For `y, y'` at which `g` vanishes, `k(g) ∩ 𝒪_y = k(g) ∩ 𝒪_{y'}`. -/
theorem pencilRing_eq_of_pos (hc : ConstOrd X k) {g : X.functionField} (hg : Transcendental k g)
    {y y' : X} (hy : coheight y = 1) (hy' : coheight y' = 1) (hgy : 0 < X.ord g y)
    (hgy' : 0 < X.ord g y') :
    pencilRing (IntermediateField.adjoin k {g}) y = pencilRing (IntermediateField.adjoin k {g}) y' := by
  have key : ∀ {y y' : X}, coheight y = 1 → coheight y' = 1 → 0 < X.ord g y → 0 < X.ord g y' →
      ∀ r, r ∈ pencilRing (IntermediateField.adjoin k {g}) y →
        r ∈ pencilRing (IntermediateField.adjoin k {g}) y' := by
    intro y y' hy hy' hgy hgy' r hr
    rw [mem_pencilRing_iff] at hr ⊢
    by_cases hr0 : r = 0
    · exact ⟨hr0 ▸ zero_mem _, hr0 ▸ zero_mem _⟩
    refine ⟨hr.1, ?_⟩
    obtain ⟨m, hm⟩ := exists_ord_eq_mul hc hg hr.1 hr0
    have h1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hr0).1 hr.2
    rw [hm y hy hgy] at h1
    have hm0 : 0 ≤ m := by
      by_contra hneg
      push Not at hneg
      nlinarith
    refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy' hr0).2 ?_
    rw [hm y' hy' hgy']
    exact mul_nonneg hm0 hgy'.le
  ext r
  exact ⟨key hy hy' hgy hgy' r, key hy' hy hgy' hgy r⟩

/-- **Claim B/C.** If `ord_y g ≤ 0` then `g⁻¹ ∈ k(g) ∩ 𝒪_y`; if `ord_y' g > 0` then it is not in
`k(g) ∩ 𝒪_{y'}`. -/
theorem inv_mem_pencilRing {g : X.functionField} (hg : Transcendental k g) {y : X}
    (hy : coheight y = 1) (hgy : X.ord g y ≤ 0) :
    g⁻¹ ∈ pencilRing (IntermediateField.adjoin k {g}) y := by
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  rw [mem_pencilRing_iff]
  refine ⟨inv_mem (IntermediateField.mem_adjoin_simple_self k g), ?_⟩
  refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero hg0)).2 ?_
  rw [ord_inv hg0]; omega

theorem inv_not_mem_pencilRing {g : X.functionField} (hg : Transcendental k g) {y : X}
    (hy : coheight y = 1) (hgy : 0 < X.ord g y) :
    g⁻¹ ∉ pencilRing (IntermediateField.adjoin k {g}) y := by
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  rw [mem_pencilRing_iff]
  rintro ⟨-, h⟩
  have := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy (inv_ne_zero hg0)).1 h
  rw [ord_inv hg0] at this; omega

/-- Elements of `k(g) ∩ 𝒪_y` (`ord_y g > 0`) have a representation `p(g)/q(g)` with `q(0) ≠ 0`. -/
theorem exists_repr_of_mem (hc : ConstOrd X k) {g : X.functionField} (hg : Transcendental k g)
    {y : X} (hy : coheight y = 1) (hgy : 0 < X.ord g y) {r : X.functionField}
    (hr : r ∈ pencilRing (IntermediateField.adjoin k {g}) y) (hr0 : r ≠ 0) :
    ∃ p q : k[X], q.coeff 0 ≠ 0 ∧ r = aeval g p / aeval g q := by
  rw [mem_pencilRing_iff] at hr
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k r).1 hr.1
  have hq0 : q ≠ 0 := by
    rintro rfl; apply hr0; simp [hpq]
  have hp0 : p ≠ 0 := by
    rintro rfl; apply hr0; simp [hpq]
  have hrO := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hr0).1 hr.2
  have hord : X.ord r y = ((p.rootMultiplicity 0 : ℤ) - q.rootMultiplicity 0) * X.ord g y := by
    rw [hpq, div_eq_mul_inv,
      Scheme.ord_mul (aeval_ne_zero hg hp0) (inv_ne_zero (aeval_ne_zero hg hq0)),
      ord_inv (aeval_ne_zero hg hq0), ord_aeval hc hy hg hgy hp0, ord_aeval hc hy hg hgy hq0]
    ring
  rw [hord] at hrO
  have hle : q.rootMultiplicity 0 ≤ p.rootMultiplicity 0 := by
    by_contra hlt
    push Not at hlt
    have : ((p.rootMultiplicity 0 : ℤ) - q.rootMultiplicity 0) < 0 := by omega
    nlinarith
  obtain ⟨p₁, hp₁, hnd₁⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  obtain ⟨q₁, hq₁, hnd₂⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 0
  have hX : (Polynomial.X - C (0 : k)) = Polynomial.X := by simp
  rw [hX] at hp₁ hq₁ hnd₁ hnd₂
  have hq₁0 : q₁.coeff 0 ≠ 0 := fun h => hnd₂ (Polynomial.X_dvd_iff.2 h)
  have hq₁n : q₁ ≠ 0 := fun h => hq₁0 (by simp [h])
  generalize p.rootMultiplicity 0 = mp at hp₁ hle
  generalize q.rootMultiplicity 0 = mq at hq₁ hle
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Polynomial.X ^ t * p₁, q₁, hq₁0, ?_⟩
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  have hq₁' : aeval g q₁ ≠ 0 := aeval_ne_zero hg hq₁n
  rw [hpq]
  conv_lhs => rw [hp₁, hq₁]
  simp only [map_mul, map_pow, aeval_X, pow_add]
  field_simp

/-- `k(g) ∩ 𝒪_y` has residue field `k` when `ord_y g > 0`. -/
theorem isKRational_of_pos (hc : ConstOrd X k) {g : X.functionField} (hg : Transcendental k g)
    (y : CodimOne X) (hgy : 0 < X.ord g y.1) :
    IsKRational (IntermediateField.adjoin k {g}) y := by
  intro r hr
  by_cases hr0 : r = 0
  · exact ⟨0, fun ⟨u, _, hu⟩ => by simp [hr0] at hu⟩
  obtain ⟨p, q, hq, hrpq⟩ := exists_repr_of_mem hc hg y.2 hgy hr hr0
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  set a : k := p.coeff 0 / q.coeff 0 with ha
  refine ⟨a, ?_⟩
  rintro ⟨u, hu, hmul⟩
  set N : k[X] := p - C a * q with hN
  have hN0 : N.coeff 0 = 0 := by
    simp [hN, ha, mul_div_cancel₀ _ hq]
    field_simp
    ring
  have hrA : r - algebraMap k X.functionField a = aeval g N / aeval g q := by
    have hq' : aeval g q ≠ 0 := aeval_ne_zero hg hq0
    rw [hrpq, hN]
    simp only [map_sub, map_mul, aeval_C]
    field_simp
  have hNn : N ≠ 0 := by
    intro hNz
    rw [hNz, map_zero, zero_div] at hrA
    rw [hrA, zero_mul] at hmul
    exact zero_ne_one hmul
  have hord : 0 < X.ord (r - algebraMap k X.functionField a) y.1 := by
    rw [hrA, div_eq_mul_inv, Scheme.ord_mul (aeval_ne_zero hg hNn)
      (inv_ne_zero (aeval_ne_zero hg hq0)), ord_inv (aeval_ne_zero hg hq0),
      ord_aeval hc y.2 hg hgy hNn, ord_aeval_of_coeff_ne_zero hc y.2 hg hgy hq]
    have : 0 < N.rootMultiplicity 0 := by
      rw [Polynomial.rootMultiplicity_pos hNn]
      simpa [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] using hN0
    have : (0 : ℤ) < N.rootMultiplicity 0 := by exact_mod_cast this
    nlinarith
  have hne : r - algebraMap k X.functionField a ≠ 0 := by
    intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hmul; exact zero_ne_one hmul
  have hu1 := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hu0).1
    ((mem_pencilRing_iff.1 hu).2)
  have h2 : X.ord ((r - algebraMap k X.functionField a) * u) y.1 = X.ord 1 y.1 := by rw [hmul]
  rw [Scheme.ord_mul hne hu0, ord_one] at h2
  omega

theorem isVertical_of_pos {g : X.functionField} (hg : Transcendental k g) (y : CodimOne X)
    (hgy : 0 < X.ord g y.1) : IsVertical (IntermediateField.adjoin k {g}) y := by
  intro h
  apply inv_not_mem_pencilRing hg y.2 hgy
  rw [h]
  show g⁻¹ ∈ IntermediateField.adjoin k {g}
  exact inv_mem (IntermediateField.mem_adjoin_simple_self k g)

/-- The vertical divisors over the place of `y₀` (`ord_{y₀} g > 0`) are exactly those where `g`
vanishes. -/
theorem components_eq_of_pos (hc : ConstOrd X k) {g : X.functionField} (hg : Transcendental k g)
    (y₀ : CodimOne X) (h0 : 0 < X.ord g y₀.1) :
    {y' : CodimOne X | IsVertical (IntermediateField.adjoin k {g}) y' ∧
        pencilRing (IntermediateField.adjoin k {g}) y'.1 =
          pencilRing (IntermediateField.adjoin k {g}) y₀.1} =
      {y' | 0 < X.ord g y'.1} := by
  ext y'
  constructor
  · rintro ⟨-, hr⟩
    by_contra hpos
    have h1 := inv_mem_pencilRing hg y'.2 (not_lt.mp hpos)
    rw [hr] at h1
    exact inv_not_mem_pencilRing hg y₀.2 h0 h1
  · intro hpos
    exact ⟨isVertical_of_pos hg y' hpos, pencilRing_eq_of_pos hc hg y'.2 y₀.2 hpos h0⟩

theorem adjoin_inv_eq {g : X.functionField} (hg : Transcendental k g) :
    IntermediateField.adjoin k {g⁻¹} = IntermediateField.adjoin k {g} := by
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k g)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self k g⁻¹)
    simpa using this

theorem transcendental_inv {g : X.functionField} (hg : Transcendental k g) :
    Transcendental k g⁻¹ := by
  intro h
  apply hg
  have := h.inv
  simpa using this

end Valuation

end KLOS.Plin

end
