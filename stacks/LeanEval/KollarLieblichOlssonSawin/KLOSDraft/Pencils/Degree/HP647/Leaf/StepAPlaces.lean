module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.StepAFibre

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7): the places of `k(u)` seen from `X`

For `u` transcendental over `k`, `F = k(u)` and a codimension-one point `y'` of `X`:
* at infinity (`ord_{y'} u < 0`): all such `y'` are vertical, with the same ring, and
  `fibreMult F y' = - ord_{y'} u`;
* at a finite place (`ord_y u ≥ 0`, `y` vertical): there is an irreducible `P` with
  `{y' vertical over the place of y} = {y' | ord_{y'} P(u) > 0}`, and then
  `fibreMult F y' = ord_{y'} P(u)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS KLOS.StepA Polynomial

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u}
  [Field k] [Algebra k X.functionField]

theorem transcendental_ne_zero {u : X.functionField} (hu : Transcendental k u) : u ≠ 0 := by
  rintro rfl; exact hu isAlgebraic_zero

theorem aeval_mem_adjoin' {u : X.functionField} (P : k[X]) :
    aeval u P ∈ IntermediateField.adjoin k {u} :=
  IntermediateField.algebra_adjoin_le_adjoin k {u} (Polynomial.aeval_mem_adjoin_singleton k u)

theorem nonneg_mul_neg_iff {j c : ℤ} (hc : c < 0) : 0 ≤ j * c ↔ j ≤ 0 := by
  constructor
  · intro h; by_contra hj; push Not at hj; nlinarith
  · intro h; nlinarith

theorem nonneg_mul_pos_iff {j c : ℤ} (hc : 0 < c) : 0 ≤ j * c ↔ 0 ≤ j := by
  constructor
  · intro h; by_contra hj; push Not at hj; nlinarith
  · intro h; nlinarith

section Inf

variable (hκ : IsConstantField X k) {u : X.functionField} (hu : Transcendental k u)
include hκ hu

theorem exists_ord_inf {a : X.functionField} (ha : a ∈ IntermediateField.adjoin k {u})
    (ha0 : a ≠ 0) :
    ∃ j : ℤ, ∀ y' : CodimOne X, X.ord u y'.1 < 0 → X.ord a y'.1 = j * X.ord u y'.1 := by
  obtain ⟨Q1, Q2, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) _).1 ha
  exact ⟨_, fun y' hneg => (dvalAt hκ y').rat_ord_pole hu hneg ha0 h⟩

theorem isVertical_of_inf {y' : CodimOne X} (hneg : X.ord u y'.1 < 0) :
    IsVertical (IntermediateField.adjoin k {u}) y' :=
  (isVertical_iff _ y').2 ⟨u, IntermediateField.mem_adjoin_simple_self k u,
    transcendental_ne_zero hu, hneg⟩

theorem pencilRing_eq_of_inf {y y' : CodimOne X} (hy : X.ord u y.1 < 0) (hy' : X.ord u y'.1 < 0) :
    pencilRing (IntermediateField.adjoin k {u}) y.1 =
      pencilRing (IntermediateField.adjoin k {u}) y'.1 := by
  rw [pencilRing_eq_iff]
  intro a ha ha0
  obtain ⟨j, hj⟩ := exists_ord_inf hκ hu ha ha0
  rw [hj y hy, hj y' hy', nonneg_mul_neg_iff hy, nonneg_mul_neg_iff hy']

theorem inf_of_pencilRing_eq {y y' : CodimOne X} (hy : X.ord u y.1 < 0)
    (h : pencilRing (IntermediateField.adjoin k {u}) y'.1 =
      pencilRing (IntermediateField.adjoin k {u}) y.1) : X.ord u y'.1 < 0 := by
  have := (pencilRing_eq_iff _ y y').1 h.symm u (IntermediateField.mem_adjoin_simple_self k u)
    (transcendental_ne_zero hu)
  by_contra hc; push Not at hc
  omega

theorem fibreMult_inf {y' : CodimOne X} (hneg : X.ord u y'.1 < 0) :
    (fibreMult (IntermediateField.adjoin k {u}) y' : ℤ) = - X.ord u y'.1 := by
  have hv := isVertical_of_inf hκ hu hneg
  have hu0 := transcendental_ne_zero hu
  have hpos := KLOS.Pdeg.fibreMult_pos _ hv
  obtain ⟨g, hg, hg0, hge⟩ := KLOS.Pdeg.exists_ord_eq_fibreMult _ hv
  obtain ⟨j, hj⟩ := exists_ord_inf hκ hu hg hg0
  have h1 : (fibreMult (IntermediateField.adjoin k {u}) y' : ℤ) ≤ - X.ord u y'.1 := by
    have := KLOS.Pdeg.fibreMult_le (IntermediateField.adjoin k {u}) (y := y')
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k u))
      (inv_ne_zero hu0) (by rw [KLOS.ord_inv hu0]; omega)
    rwa [KLOS.ord_inv hu0] at this
  have h2 : - X.ord u y'.1 ≤ (fibreMult (IntermediateField.adjoin k {u}) y' : ℤ) := by
    have e := hj y' hneg
    rw [hge] at e
    have hj1 : j ≤ -1 := by
      by_contra hc; push Not at hc
      nlinarith
    nlinarith
  omega

end Inf

section Fin

variable (hκ : IsConstantField X k) {u : X.functionField} (hu : Transcendental k u)
include hκ hu

theorem pos_imp_nonneg {P : k[X]} (hP : Irreducible P) {y' : CodimOne X}
    (hpos : 0 < X.ord (aeval u P) y'.1) : 0 ≤ X.ord u y'.1 := by
  by_contra h; push Not at h
  have h1 : X.ord (aeval u P) y'.1 = P.natDegree * X.ord u y'.1 :=
    (dvalAt hκ y').ord_aeval_pole hu h P.natDegree P rfl hP.ne_zero
  have hd : 0 < P.natDegree := hP.natDegree_pos
  have : (P.natDegree : ℤ) * X.ord u y'.1 < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hd) h
  omega

theorem idealI_eq_of_pos {P : k[X]} (hP : Irreducible P) {y' : CodimOne X}
    (hpos : 0 < X.ord (aeval u P) y'.1) :
    ∃ hnn : 0 ≤ X.ord u y'.1, DVal.idealI (dvalAt hκ y') hu hnn = Ideal.span {P} := by
  have hnn := pos_imp_nonneg hκ hu hP hpos
  refine ⟨hnn, ?_⟩
  haveI := DVal.isPrime_idealI (dvalAt hκ y') hu hnn
  haveI : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  refine (Ideal.IsMaximal.eq_of_le this (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Or.inr hpos

theorem fin_class {y : CodimOne X} (hv : IsVertical (IntermediateField.adjoin k {u}) y)
    (hnn : 0 ≤ X.ord u y.1) :
    ∃ P : k[X], Irreducible P ∧ ∀ y' : CodimOne X,
      (IsVertical (IntermediateField.adjoin k {u}) y' ∧
        pencilRing (IntermediateField.adjoin k {u}) y'.1 =
          pencilRing (IntermediateField.adjoin k {u}) y.1) ↔ 0 < X.ord (aeval u P) y'.1 := by
  have hne : DVal.idealI (dvalAt hκ y) hu hnn ≠ ⊥ := by
    intro hbot
    replace hbot := (DVal.eq_bot_iff_ord_zero (dvalAt hκ y) hu hnn).1 hbot
    obtain ⟨a, ha, ha0, hneg⟩ := (isVertical_iff _ y).1 hv
    obtain ⟨Q1, Q2, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) _).1 ha
    obtain ⟨hQ1, hQ2, hs⟩ := (dvalAt hκ y).rat_ord_split hu ha0 h
    have e1 := hbot Q1 hQ1
    have e2 := hbot Q2 hQ2
    simp only [dvalAt_ord] at hs e1 e2
    omega
  obtain ⟨P, hP, hI⟩ := DVal.exists_irreducible_generator (dvalAt hκ y) hu hnn hne
  have hpy := DVal.ord_aeval_gen_pos (dvalAt hκ y) hu hnn hP hI
  simp only [dvalAt_ord] at hpy
  have hP0 : aeval u P ≠ 0 := DVal.aeval_ne_zero hu hP.ne_zero
  refine ⟨P, hP, fun y' => ⟨?_, ?_⟩⟩
  · rintro ⟨hv', hring⟩
    have := (pencilRing_eq_iff _ y y').1 hring.symm (aeval u P)⁻¹
      (IntermediateField.inv_mem _ (aeval_mem_adjoin' P)) (inv_ne_zero hP0)
    rw [KLOS.ord_inv hP0, KLOS.ord_inv hP0] at this
    omega
  · intro hpos
    obtain ⟨hnn', hI'⟩ := idealI_eq_of_pos hκ hu hP hpos
    refine ⟨(isVertical_iff _ y').2 ⟨(aeval u P)⁻¹,
      IntermediateField.inv_mem _ (aeval_mem_adjoin' P), inv_ne_zero hP0, ?_⟩, ?_⟩
    · rw [KLOS.ord_inv hP0]; omega
    rw [pencilRing_eq_iff]
    intro a ha ha0
    obtain ⟨Q1, Q2, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) _).1 ha
    obtain ⟨j, hj⟩ := DVal.exists_ord_rat_fin hu hP ha0 h
    have e1 := hj (dvalAt hκ y') hnn' hI'
    have e2 := hj (dvalAt hκ y) hnn hI
    simp only [dvalAt_ord] at e1 e2
    rw [e1, e2, nonneg_mul_pos_iff hpos, nonneg_mul_pos_iff hpy]

theorem fibreMult_fin {P : k[X]} (hP : Irreducible P) {y' : CodimOne X}
    (hv' : IsVertical (IntermediateField.adjoin k {u}) y')
    (hpos : 0 < X.ord (aeval u P) y'.1) :
    (fibreMult (IntermediateField.adjoin k {u}) y' : ℤ) = X.ord (aeval u P) y'.1 := by
  have hP0 : aeval u P ≠ 0 := DVal.aeval_ne_zero hu hP.ne_zero
  obtain ⟨hnn', hI'⟩ := idealI_eq_of_pos hκ hu hP hpos
  have hfpos := KLOS.Pdeg.fibreMult_pos _ hv'
  obtain ⟨g, hg, hg0, hge⟩ := KLOS.Pdeg.exists_ord_eq_fibreMult _ hv'
  have h1 := KLOS.Pdeg.fibreMult_le (IntermediateField.adjoin k {u}) (y := y')
    (aeval_mem_adjoin' P) hP0 hpos
  obtain ⟨Q1, Q2, h⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) _).1 hg
  obtain ⟨j, hj⟩ := DVal.exists_ord_rat_fin hu hP hg0 h
  have e1 := hj (dvalAt hκ y') hnn' hI'
  simp only [dvalAt_ord] at e1
  rw [hge] at e1
  have hj1 : 1 ≤ j := by
    by_contra hc; push Not at hc
    have : j ≤ 0 := by omega
    nlinarith
  nlinarith

end Fin

end KLOS.HP647.Leaf

end
