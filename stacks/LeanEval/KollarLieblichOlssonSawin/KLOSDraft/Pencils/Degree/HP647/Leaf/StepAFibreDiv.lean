module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepAPlaces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.StepABook
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7): the fibre divisors of `k(t/s)`

For `s, t ∈ L(E)` mobile, with `t/s` transcendental, every vertical fibre divisor of `F = k(t/s)`
is `div g + d E` for some `g ≠ 0`, `d ≥ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS KLOS.StepA Polynomial

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u}
  [Field k] [Algebra k X.functionField]

theorem transcendental_of_trdeg_adjoin {K : Type*} [Field K] [Algebra k K] {u : K}
    (h : Algebra.trdeg k (IntermediateField.adjoin k {u}) = 1) : Transcendental k u := by
  intro hal
  have hint : IsIntegral k u := hal.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  rw [trdeg_eq_zero_iff.2 inferInstance] at h
  exact zero_ne_one h

theorem ord_div_eq {s t : X.functionField} (hs : s ≠ 0) (ht : t ≠ 0) (y : X) :
    X.ord (t / s) y = X.ord t y - X.ord s y := by
  rw [div_eq_mul_inv, Scheme.ord_mul ht (inv_ne_zero hs), KLOS.ord_inv hs]
  ring

theorem fibreDiv_eq (hκ : IsConstantField X k) (E : Div X) {s t : X.functionField}
    (hs : s ≠ 0) (ht : t ≠ 0)
    (hsE : ∀ y : CodimOne X, 0 ≤ X.ord s y.1 + E y)
    (htE : ∀ y : CodimOne X, 0 ≤ X.ord t y.1 + E y)
    (hmob : ∀ y : CodimOne X, ¬ (0 < X.ord s y.1 + E y ∧ 0 < X.ord t y.1 + E y))
    (hu : Transcendental k (t / s)) {y : CodimOne X}
    (hv : IsVertical (IntermediateField.adjoin k {t / s}) y) :
    ∃ (g : X.functionField) (d : ℕ), g ≠ 0 ∧ 0 < d ∧
      fibreDiv (IntermediateField.adjoin k {t / s}) y = divisorOf g + d • E := by
  have hP : ∀ y' : CodimOne X, X.ord (t / s) y'.1 < 0 →
      0 < X.ord s y'.1 + E y' ∧ X.ord (t / s) y'.1 = -(X.ord s y'.1 + E y') := by
    intro y' h
    rw [ord_div_eq hs ht] at h ⊢
    have := hsE y'; have := htE y'; have := hmob y'
    constructor <;> omega
  have hQ : ∀ y' : CodimOne X, 0 ≤ X.ord (t / s) y'.1 → X.ord s y'.1 + E y' = 0 := by
    intro y' h
    rw [ord_div_eq hs ht] at h
    have := hsE y'; have := htE y'; have := hmob y'
    omega
  by_cases hinf : X.ord (t / s) y.1 < 0
  · refine ⟨s, 1, hs, one_pos, funext fun y' => ?_⟩
    simp only [fibreDiv, Pi.add_apply, divisorOf, one_smul]
    split_ifs with h
    · have h1 := inf_of_pencilRing_eq hκ hu hinf h.2
      have := fibreMult_inf hκ hu h1
      have := hP y' h1
      omega
    · by_cases h1 : X.ord (t / s) y'.1 < 0
      · exact absurd ⟨isVertical_of_inf hκ hu h1, pencilRing_eq_of_inf hκ hu h1 hinf⟩ h
      · push Not at h1
        have := hQ y' h1
        omega
  · push Not at hinf
    obtain ⟨P, hPi, hcl⟩ := fin_class hκ hu hv hinf
    have hd : 0 < P.natDegree := hPi.natDegree_pos
    have hP0 : aeval (t / s) P ≠ 0 := DVal.aeval_ne_zero hu hPi.ne_zero
    refine ⟨s ^ P.natDegree * aeval (t / s) P, P.natDegree,
      mul_ne_zero (pow_ne_zero _ hs) hP0, hd, funext fun y' => ?_⟩
    have hord : X.ord (s ^ P.natDegree * aeval (t / s) P) y'.1 =
        P.natDegree * X.ord s y'.1 + X.ord (aeval (t / s) P) y'.1 := by
      rw [Scheme.ord_mul (pow_ne_zero _ hs) hP0]
      have := (dvalAt hκ y').ord_pow hs P.natDegree
      simp only [dvalAt_ord] at this
      rw [this]
    have hE' : (P.natDegree • E) y' = P.natDegree * E y' := by simp
    simp only [fibreDiv, Pi.add_apply, divisorOf, hE', hord]
    by_cases hpos : 0 < X.ord (aeval (t / s) P) y'.1
    · rw [if_pos ((hcl y').2 hpos)]
      have := fibreMult_fin hκ hu hPi ((hcl y').2 hpos).1 hpos
      have hnn := pos_imp_nonneg hκ hu hPi hpos
      have hq := hQ y' hnn
      have e : (P.natDegree : ℤ) * (X.ord s y'.1 + E y') = 0 := by rw [hq]; ring
      linarith
    · rw [if_neg (fun h => hpos ((hcl y').1 h))]
      by_cases h1 : X.ord (t / s) y'.1 < 0
      · have h2 : X.ord (aeval (t / s) P) y'.1 = P.natDegree * X.ord (t / s) y'.1 :=
          (dvalAt hκ y').ord_aeval_pole hu h1 P.natDegree P rfl hPi.ne_zero
        obtain ⟨h3, h4⟩ := hP y' h1
        rw [h2, h4]
        nlinarith
      · push Not at h1
        have h2 := hQ y' h1
        have h3 := (DVal.aeval_zero_or_nonneg (dvalAt hκ y') (transcendental_ne_zero hu) h1 P)
        rcases h3 with h3 | h3
        · exact absurd h3 hP0
        · simp only [dvalAt_ord] at h3
          have e : (P.natDegree : ℤ) * (X.ord s y'.1 + E y') = 0 := by rw [h2]; ring
          linarith

section Main

variable {f : X ⟶ Spec (.of k)}

omit [IsNormal X] [Algebra k X.functionField] in
/-- `fibreDiv_pairField`, given the transcendence degree of the pair field. -/
theorem fibreDiv_pairField_aux [IsProper f] (hX : NPVar X k f) (H E : Div X) (m : ℕ) (hm : 1 ≤ m)
    (hE : LinEquiv X E (m • H)) (hEq : IsQCartier E) (s t : X.functionField)
    (hst : letI := functionFieldAlgebra f; IsPair k E s t)
    (htr : letI := functionFieldAlgebra f; PencilField.IsPencil f (pairField (k := k) s t)) :
    letI := functionFieldAlgebra f
    ∀ y, pVertical f (pairField (k := k) s t) y →
      IsQCartier (fibreDiv (pairField (k := k) s t) y) ∧
        LinSimilar (fibreDiv (pairField (k := k) s t) y) H := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hs0 : s ≠ 0 := by
    intro h; have := hst.li.ne_zero 0; simp [h] at this
  have ht0 : t ≠ 0 := by
    intro h; have := hst.li.ne_zero 1; simp [h] at this
  have hu : Transcendental k (t / s) := transcendental_of_trdeg_adjoin htr
  have hsL := (mem_L_iff k E hκ s).1 hst.mem_s
  have htL := (mem_L_iff k E hκ t).1 hst.mem_t
  intro y hy
  obtain ⟨g, d, hg, hd, heq⟩ := fibreDiv_eq hκ E hs0 ht0
    (fun y => by
      rcases hsL with h | h
      · exact absurd h hs0
      · exact h y)
    (fun y => by
      rcases htL with h | h
      · exact absurd h ht0
      · exact h y)
    hst.mobile hu hy
  have heq' : fibreDiv (pairField (k := k) s t) y = divisorOf g + d • E := heq
  rw [heq']
  exact fibre_bookkeeping hm hE hEq hg hd

end Main

end KLOS.HP647.Leaf

end
