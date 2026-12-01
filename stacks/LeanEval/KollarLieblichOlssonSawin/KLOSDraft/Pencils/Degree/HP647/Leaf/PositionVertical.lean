module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Vertical points of `k(t/s)` lie in the zero locus of a binary form in `(t, s)`

For `s, t ∈ L(E)` and a codimension-one point `y` with `k(t/s) ⊄ 𝒪_{X,y}` (`IsVertical`), there is
a binary form `P` of positive degree `d` with `P(t,s) ≠ 0` and `ord_y (P(t,s)) + d E(y) ≠ 0`, i.e.
`y ∈ Supp (div P(t,s) + d E)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]

variable [Algebra k X.functionField] in
/-- The binary form `P` evaluated at `(t, s)`: `P(t,s) ∈ K(X)`. -/
def binEval (P : MvPolynomial (Fin 2) k) (s t : X.functionField) : X.functionField :=
  MvPolynomial.aeval ![t, s] P

variable [Algebra k X.functionField] in
/-- The zero locus of `P(t,s)` as a section of `𝒪(dE)`: `Supp (div P(t,s) + d E)`. -/
def formSupp (E : Div X) (s t : X.functionField) (d : ℕ) (P : MvPolynomial (Fin 2) k) : Set X :=
  (divisorOf (binEval P s t) + d • E).supp

section Vertical

variable {f : X ⟶ Spec (.of k)}

/-- Membership in the local ring at a codimension-one point of a normal scheme. -/
theorem mem_loc_iff_ord [IsNormal X] {y : X} (hy : coheight y = 1) {z : X.functionField}
    (hz : z ≠ 0) : z ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range ↔ 0 ≤ X.ord z y :=
  Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hz

/-- The homogenisation `Σ qᵢ X₀ⁱ X₁^{d-i}` of a polynomial `q` of degree `≤ d`. -/
def homog (d : ℕ) (q : Polynomial k) : MvPolynomial (Fin 2) k :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.monomial
    (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (q.coeff i)

theorem homog_isHomogeneous (d : ℕ) (q : Polynomial k) : (homog d q).IsHomogeneous d := by
  unfold homog
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  omega

theorem binEval_homog [Algebra k X.functionField] {s t : X.functionField} (hs : s ≠ 0) {d : ℕ}
    {q : Polynomial k} (hq : q.natDegree ≤ d) :
    binEval (homog d q) s t = s ^ d * Polynomial.aeval (t / s) q := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  unfold binEval homog
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add])]
  simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : s ^ d = s ^ (d - i) * s ^ i := by rw [← pow_add]; congr 1; omega
  rw [this, div_pow, Algebra.smul_def]
  field_simp

/-- (C) vertical points of `k(t/s)` lie in `Supp(div P(t,s) + dE)` for some binary form `P`. -/
theorem vertical_mem_formSupp (hX : NPVar X k f) (E : Div X)
    (s t : X.functionField) (hs : letI := functionFieldAlgebra f; s ∈ L k E)
    (ht : letI := functionFieldAlgebra f; t ∈ L k E) (y : CodimOne X)
    (hy : letI := functionFieldAlgebra f; IsVertical (pairField (k := k) s t) y) :
    letI := functionFieldAlgebra f
    ∃ (d : ℕ) (P : MvPolynomial (Fin 2) k), 1 ≤ d ∧ P.IsHomogeneous d ∧ binEval P s t ≠ 0 ∧
      y.1 ∈ formSupp E s t d P := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hy1 : coheight y.1 = 1 := y.2
  have hsupp : ∀ (d : ℕ) (P : MvPolynomial (Fin 2) k),
      X.ord (binEval P s t) y.1 + d * E y ≠ 0 → y.1 ∈ formSupp E s t d P := by
    intro d P hne
    simp only [formSupp, Div.supp, Set.mem_iUnion]
    refine ⟨y, ?_, subset_closure rfl⟩
    simpa [Function.mem_support, divisorOf] using hne
  have hk : ∀ c : k, algebraMap k X.functionField c ∈
      (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · rw [mem_loc_iff_ord hy1 ((map_ne_zero_iff _ (algebraMap k _).injective).2 hc),
        ord_algebraMap_eq_zero k hκ hc]
  have hs' : s = 0 ∨ 0 ≤ X.ord s y.1 + E y := by
    rcases (mem_L k hκ).1 hs with h | h
    · exact Or.inl h
    · exact Or.inr (h y)
  have ht' : t = 0 ∨ 0 ≤ X.ord t y.1 + E y := by
    rcases (mem_L k hκ).1 ht with h | h
    · exact Or.inl h
    · exact Or.inr (h y)
  by_cases hs1 : s ≠ 0 ∧ 0 < X.ord s y.1 + E y
  · refine ⟨1, MvPolynomial.X 1, le_rfl, MvPolynomial.isHomogeneous_X _ _, ?_⟩
    have : binEval (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) s t = s := by simp [binEval]
    rw [this]
    refine ⟨hs1.1, hsupp 1 _ ?_⟩
    rw [this]; simp only [Nat.cast_one, one_mul]; omega
  by_cases ht1 : t ≠ 0 ∧ 0 < X.ord t y.1 + E y
  · refine ⟨1, MvPolynomial.X 0, le_rfl, MvPolynomial.isHomogeneous_X _ _, ?_⟩
    have : binEval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) s t = t := by simp [binEval]
    rw [this]
    refine ⟨ht1.1, hsupp 1 _ ?_⟩
    rw [this]; simp only [Nat.cast_one, one_mul]; omega
  -- remaining case: `u = t/s` lies in the local ring
  have hord_pow : ∀ {a : X.functionField}, a ≠ 0 → ∀ m : ℕ, X.ord (a ^ m) y.1 = m * X.ord a y.1 := by
    intro a ha m
    induction m with
    | zero => simp [ord_one]
    | succ n ih =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero n ha) ha, ih]; push_cast; ring
  let locA : Subalgebra k X.functionField :=
    { (algebraMap (X.presheaf.stalk y.1) X.functionField).range.toSubsemiring with
      algebraMap_mem' := hk }
  have hlocA : ∀ z, z ∈ locA ↔ z ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range :=
    fun z => Iff.rfl
  have hu : t / s ∈ locA := by
    rw [hlocA]
    by_cases hu0 : t / s = 0
    · rw [hu0]; exact zero_mem _
    · have hs0 : s ≠ 0 := fun h => hu0 (by simp [h])
      have ht0 : t ≠ 0 := fun h => hu0 (by simp [h])
      rw [mem_loc_iff_ord hy1 hu0, div_eq_mul_inv, Scheme.ord_mul ht0 (inv_ne_zero hs0),
        ord_inv hs0]
      rcases hs' with h | h
      · exact absurd h hs0
      rcases ht' with h' | h'
      · exact absurd h' ht0
      have h1 : ¬ (0 < X.ord s y.1 + E y) := fun hh => hs1 ⟨hs0, hh⟩
      have h2 : ¬ (0 < X.ord t y.1 + E y) := fun hh => ht1 ⟨ht0, hh⟩
      omega
  obtain ⟨a, haF, haloc⟩ : ∃ a ∈ pairField (k := k) s t,
      a ∉ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
    by_contra hcon
    push Not at hcon
    apply hy
    exact inf_of_le_left fun a ha => hcon a ha
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k a).1 haF
  have hadj : Algebra.adjoin k {t / s} ≤ locA := Algebra.adjoin_le (by simpa using hu)
  have hpm : Polynomial.aeval (t / s) p ∈ (algebraMap (X.presheaf.stalk y.1)
      X.functionField).range := hadj (Polynomial.aeval_mem_adjoin_singleton k _)
  have hqm : Polynomial.aeval (t / s) q ∈ (algebraMap (X.presheaf.stalk y.1)
      X.functionField).range := hadj (Polynomial.aeval_mem_adjoin_singleton k _)
  have hq0 : Polynomial.aeval (t / s) q ≠ 0 := by
    intro h
    apply haloc
    rw [hpq, h, div_zero]; exact zero_mem _
  have hp0 : Polynomial.aeval (t / s) p ≠ 0 := by
    intro h
    apply haloc
    rw [hpq, h, zero_div]; exact zero_mem _
  have ha0 : a ≠ 0 := fun h => haloc (h ▸ zero_mem _)
  have hqord : 0 < X.ord (Polynomial.aeval (t / s) q) y.1 := by
    have h1 := (mem_loc_iff_ord hy1 hp0).1 hpm
    have h2 := (mem_loc_iff_ord hy1 hq0).1 hqm
    have h3 : ¬ 0 ≤ X.ord a y.1 := fun h => haloc ((mem_loc_iff_ord hy1 ha0).2 h)
    rw [hpq, div_eq_mul_inv, Scheme.ord_mul hp0 (inv_ne_zero hq0), ord_inv hq0] at h3
    omega
  have hconst : ∀ {u : X.functionField}, u = 0 →
      0 < X.ord (Polynomial.aeval u q) y.1 → Polynomial.aeval u q ≠ 0 → False := by
    intro u hu0 hpos hne
    have hz : Polynomial.aeval u q = algebraMap k X.functionField (q.coeff 0) := by
      rw [hu0, Polynomial.aeval_def, Polynomial.eval₂_at_zero]
    have hc : q.coeff 0 ≠ 0 := fun h => hne (by rw [hz, h, map_zero])
    rw [hz, ord_algebraMap_eq_zero k hκ hc] at hpos
    exact lt_irrefl _ hpos
  have hs0 : s ≠ 0 := by
    intro hs0
    exact hconst (by rw [hs0, div_zero]) hqord hq0
  have ht0 : t ≠ 0 := by
    intro ht0
    exact hconst (by rw [ht0, zero_div]) hqord hq0
  have hse : X.ord s y.1 + E y = 0 := by
    rcases hs' with h | h
    · exact absurd h hs0
    · by_contra hne
      exact hs1 ⟨hs0, by omega⟩
  have hdeg : 1 ≤ q.natDegree := by
    by_contra hd
    have hd0 : q.natDegree = 0 := by omega
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hq0' : q.coeff 0 ≠ 0 := by
      intro h; apply hq0; rw [hqC, h]; simp
    have : Polynomial.aeval (t / s) q = algebraMap k X.functionField (q.coeff 0) := by
      conv_lhs => rw [hqC]
      simp
    rw [this, ord_algebraMap_eq_zero k hκ hq0'] at hqord
    exact lt_irrefl _ hqord
  refine ⟨q.natDegree, homog q.natDegree q, hdeg, homog_isHomogeneous _ _, ?_⟩
  rw [binEval_homog hs0 le_rfl]
  have hne : s ^ q.natDegree * Polynomial.aeval (t / s) q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hs0) hq0
  refine ⟨hne, hsupp _ _ ?_⟩
  rw [binEval_homog hs0 le_rfl, Scheme.ord_mul (pow_ne_zero _ hs0) hq0, hord_pow hs0]
  have : (q.natDegree : ℤ) * X.ord s y.1 + X.ord (Polynomial.aeval (t / s) q) y.1 +
      q.natDegree * E y = X.ord (Polynomial.aeval (t / s) q) y.1 := by
    have : (q.natDegree : ℤ) * (X.ord s y.1 + E y) = 0 := by rw [hse, mul_zero]
    linarith
  rw [this]; exact hqord.ne'

end Vertical

end KLOS.HP647.Leaf

end
