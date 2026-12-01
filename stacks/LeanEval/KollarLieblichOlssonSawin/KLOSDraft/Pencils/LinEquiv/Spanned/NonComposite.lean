module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.UniquePlace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.OnePlace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.Places

set_option maxSynthPendingDepth 3

/-!
# `k(h)` is algebraically closed in `K(X)` (book 6.5.7 (b), cluster P-lin)

The key step "`F = k(h)`": proved from `eq_of_unique_place` (`UniquePlace.lean`, pure field
theory) and `residue_algebraic_mem` (`Residue.lean`, geometric integrality), using `exists_vertical_of_place` (every place of `E` is a vertical divisor) and
`same_ring_of_connected` (connectedness: all of `S₁` lies over one place).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem isNonComposite_adjoin (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ h : X.functionField, Transcendental k h →
    ∀ S₁ S₂ : Set (CodimOne X), S₁.Finite → S₂.Finite → S₂.Nonempty →
      (∀ y : CodimOne X, y ∈ S₁ ↔ 0 < X.ord h y.1) →
      (∀ y : CodimOne X, y ∈ S₂ ↔ X.ord h y.1 < 0) →
      (∀ y ∈ S₁, X.ord h y.1 = 1) → (∃ y ∈ S₁, IsGeomIntegralDiv f y) →
      IsConnected (tSupp S₁ \ (tSupp S₁ ∩ tSupp S₂)) →
      IsNonComposite (IntermediateField.adjoin k {h}) := by
  letI := functionFieldAlgebra f
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.charZero
  intro h hh S₁ S₂ hS₁fin hS₂fin hS₂ne hS₁ hS₂ hS1 ⟨y₁, hy₁S, hy₁g⟩ hconn a ha
  have hc := constOrd_functionFieldAlgebra f
  have hh0 : h ≠ 0 := fun h' => hh ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h']⟩
  set F₀ : IntermediateField k X.functionField := IntermediateField.adjoin k {h} with hF₀
  let E' : IntermediateField F₀ X.functionField := IntermediateField.adjoin F₀ {a}
  let E : IntermediateField k X.functionField := E'.restrictScalars k
  have hFE : F₀ ≤ E := fun x hx => E'.algebraMap_mem ⟨x, hx⟩
  have haE : a ∈ E := IntermediateField.mem_adjoin_simple_self F₀ a
  have hhE : h ∈ E := hFE (IntermediateField.mem_adjoin_simple_self k h)
  have hEalg : ∀ x ∈ E, IsAlgebraic F₀ x := by
    haveI := IntermediateField.isAlgebraic_adjoin_simple (K := F₀) (x := a) ha.isIntegral
    intro x hx
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : E'))
  have hpenc : Algebra.trdeg k E = 1 :=
    (trdeg_eq_of_le_of_isAlgebraic hFE hEalg).trans (trdeg_adjoin_simple hh)
  have hcoe0 : ∀ x : E, (x : X.functionField) = 0 ↔ x = 0 := fun x => by
    simp
  let V₁ : ValuationSubring E :=
    { toSubring := (algebraMap (X.presheaf.stalk y₁.1) X.functionField).range.comap
        (algebraMap E X.functionField)
      mem_or_inv_mem' := by
        intro x
        by_cases hx0 : x = 0
        · left; simp [hx0]
        have hxK : (x : X.functionField) ≠ 0 := fun h' => hx0 ((hcoe0 x).1 h')
        by_cases hord : 0 ≤ X.ord (x : X.functionField) y₁.1
        · left
          exact (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 hxK).2 hord
        · right
          have hxi : ((x⁻¹ : E) : X.functionField) = (x : X.functionField)⁻¹ := rfl
          show ((x⁻¹ : E) : X.functionField) ∈
            (algebraMap (X.presheaf.stalk y₁.1) X.functionField).range
          rw [hxi]
          refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 (inv_ne_zero hxK)).2 ?_
          rw [ord_inv hxK]; omega }
  have hmem : ∀ x : E, x ∈ V₁ ↔ x = 0 ∨ 0 ≤ X.ord (x : X.functionField) y₁.1 := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxK : (x : X.functionField) ≠ 0 := fun h' => hx0 ((hcoe0 x).1 h')
    simp only [hx0, false_or]
    exact Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 hxK
  have hnon : ∀ x : E, x ∈ V₁.nonunits ↔ x = 0 ∨ 0 < X.ord (x : X.functionField) y₁.1 := by
    intro x
    rw [ValuationSubring.mem_nonunits_iff_or]
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxK : (x : X.functionField) ≠ 0 := fun h' => hx0 ((hcoe0 x).1 h')
    rw [hmem]
    have : ((x⁻¹ : E) : X.functionField) = (x : X.functionField)⁻¹ := rfl
    simp only [hx0, false_or, inv_eq_zero, this, ord_inv hxK]
    omega
  have hord₁ : X.ord h y₁.1 = 1 := hS1 y₁ hy₁S
  have hhV : (⟨h, hhE⟩ : E) ∈ V₁.nonunits :=
    (hnon _).2 (Or.inr (by show 0 < X.ord h y₁.1; rw [hord₁]; norm_num))
  have hunif : ∀ x ∈ V₁.nonunits, x / (⟨h, hhE⟩ : E) ∈ V₁ := by
    intro x hx
    rcases (hnon x).1 hx with rfl | hpos
    · simp
    have hxK : (x : X.functionField) ≠ 0 := by
      intro h'
      rw [h'] at hpos
      simp at hpos
    refine (hmem _).2 (Or.inr ?_)
    have : (((x / (⟨h, hhE⟩ : E) : E)) : X.functionField) = (x : X.functionField) * h⁻¹ := rfl
    rw [this, Scheme.ord_mul hxK (inv_ne_zero hh0), ord_inv hh0, hord₁]
    omega
  have hres : ∀ x ∈ V₁, IsIntegral (Algebra.adjoin k {h}) (x : X.functionField) →
      ∃ c : k, x - algebraMap k E c ∈ V₁.nonunits := by
    intro x hx hint
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    have hxK : (x : X.functionField) ≠ 0 := fun h' => hx0 ((hcoe0 x).1 h')
    have hxO : 0 ≤ X.ord (x : X.functionField) y₁.1 := ((hmem x).1 hx).resolve_left hx0
    have hxR : (x : X.functionField) ∈ (algebraMap (X.presheaf.stalk y₁.1) X.functionField).range :=
      (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 hxK).2 hxO
    have hhR : h ∈ (algebraMap (X.presheaf.stalk y₁.1) X.functionField).range :=
      (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 hh0).2 (by rw [hord₁]; norm_num)
    obtain ⟨Q, hQm, hQ⟩ := hint
    have hA : ∀ i, ∃ p : k[X], aeval h p = ((Q.coeff i : Algebra.adjoin k {h}) : X.functionField) := by
      intro i
      have : ((Q.coeff i : Algebra.adjoin k {h}) : X.functionField) ∈ (aeval (R := k) h).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (Q.coeff i).2
      obtain ⟨p, hp⟩ := this
      exact ⟨p, hp⟩
    choose pc hpc using hA
    have hinj : Function.Injective (aeval (R := k) h) := transcendental_iff_injective.1 hh
    have key : ∀ p : k[X], aeval h p = algebraMap k X.functionField (p.eval 0) +
        h * aeval h (divX p) := by
      intro p
      have h1 := congrArg (aeval h) (divX_mul_X_add p)
      rw [map_add, map_mul, aeval_X, aeval_C] at h1
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      linear_combination (-1 : X.functionField) * h1
    set m := Q.natDegree with hm
    let P : k[X] := ∑ i ∈ Finset.range (m + 1), C ((pc i).eval 0) * Polynomial.X ^ i
    have hPm : P.coeff m = 1 := by
      have hpcm : pc m = 1 := by
        apply hinj
        rw [hpc m, hm, hQm.coeff_natDegree]
        simp
      simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hpcm]
    have hP0 : P ≠ 0 := fun h' => by simp [h'] at hPm
    set w : X.functionField := -∑ i ∈ Finset.range (m + 1), aeval h (divX (pc i)) * (x : X.functionField) ^ i
      with hw
    have hwR : w ∈ (algebraMap (X.presheaf.stalk y₁.1) X.functionField).range := by
      refine neg_mem (Subring.sum_mem _ fun i _ => mul_mem (aeval_mem_range hc y₁.2 hhR _) (pow_mem hxR i))
    have hPx : aeval (x : X.functionField) P = h * w := by
      have h0 : ∑ i ∈ Finset.range (m + 1),
          ((Q.coeff i : Algebra.adjoin k {h}) : X.functionField) * (x : X.functionField) ^ i = 0 := by
        have := hQ
        rw [Polynomial.eval₂_eq_sum_range] at this
        exact this
      have h1 : ∀ i, algebraMap k X.functionField ((pc i).eval 0) =
          ((Q.coeff i : Algebra.adjoin k {h}) : X.functionField) - h * aeval h (divX (pc i)) := by
        intro i
        have := key (pc i)
        rw [hpc i] at this
        linear_combination (-1 : X.functionField) * this
      simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X]
      calc ∑ i ∈ Finset.range (m + 1), algebraMap k X.functionField ((pc i).eval 0) *
              (x : X.functionField) ^ i
          = ∑ i ∈ Finset.range (m + 1), (((Q.coeff i : Algebra.adjoin k {h}) : X.functionField) *
              (x : X.functionField) ^ i - h * (aeval h (divX (pc i)) * (x : X.functionField) ^ i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [h1 i]; ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, hw]; ring
    have hcond : aeval (x : X.functionField) P = 0 ∨ 0 < X.ord (aeval (x : X.functionField) P) y₁.1 := by
      by_cases h0 : aeval (x : X.functionField) P = 0
      · left; exact h0
      · right
        have hw0 : w ≠ 0 := fun hw0 => h0 (by rw [hPx, hw0, mul_zero])
        have hwo : 0 ≤ X.ord w y₁.1 :=
          (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y₁.2 hw0).1 hwR
        rw [hPx, Scheme.ord_mul hh0 hw0, hord₁]; omega
    obtain ⟨c, hc'⟩ := residue_algebraic_mem hX y₁ hy₁g (x : X.functionField) hxO P hP0 hcond
    refine ⟨c, (hnon _).2 ?_⟩
    rcases hc' with h' | h'
    · left
      exact sub_eq_zero.2 (Subtype.ext h')
    · right
      exact h'
  have huniq : ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
      (⟨h, hhE⟩ : E) ∈ V.nonunits → V = V₁ := by
    intro V hVk hhVn
    have hhVmem : (⟨h, hhE⟩ : E) ∈ V := ValuationSubring.nonunits_subset hhVn
    have hhne : (⟨h, hhE⟩ : E) ≠ 0 := fun h0 => hh0 (by simpa using congrArg Subtype.val h0)
    have hinvV : ((⟨h, hhE⟩ : E))⁻¹ ∉ V :=
      ((ValuationSubring.mem_nonunits_iff_or V).1 hhVn).resolve_left hhne
    have hVtop : V ≠ ⊤ := fun htop => hinvV (by rw [htop]; trivial)
    obtain ⟨y, -, hyr⟩ := KLOS.Rat.exists_vertical_of_place hX E hpenc V
      ⟨hVtop, by rintro _ ⟨c, rfl⟩; exact hVk c⟩
    have hVmem : ∀ x : E, x ∈ V ↔ (x : X.functionField) ∈ pencilRing E y.1 := by
      intro x
      rw [hyr]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨v, hv, he⟩
        have : v = x := Subtype.ext he
        rwa [this] at hv
    have hhy : h ∈ pencilRing E y.1 := (hVmem _).1 hhVmem
    have hnn : 0 ≤ X.ord h y.1 :=
      (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 hh0).1 (mem_pencilRing_iff.1 hhy).2
    have hinvy : h⁻¹ ∉ pencilRing E y.1 := fun hmem => hinvV ((hVmem _).2 hmem)
    have hpos : 0 < X.ord h y.1 := by
      by_contra hnot
      apply hinvy
      rw [mem_pencilRing_iff]
      refine ⟨E.inv_mem hhE, ?_⟩
      refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord y.2 (inv_ne_zero hh0)).2 ?_
      rw [ord_inv hh0]; omega
    have hyS : y ∈ S₁ := (hS₁ y).2 hpos
    have hring := same_ring_of_connected hX E hpenc hhE hh0 S₁ S₂ hS₁fin hS₁ hS₂ hS₂ne hS₂fin
      hconn y hyS y₁ hy₁S
    refine SetLike.ext fun x => ?_
    rw [hVmem x]
    have hring' : pencilRing E y.1 = pencilRing E y₁.1 := hring
    rw [hring', mem_pencilRing_iff]
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  have hkV₁ : ∀ c : k, algebraMap k E c ∈ V₁ := by
    intro c
    refine (hmem _).2 ?_
    by_cases hc0 : c = 0
    · left; simp [hc0]
    · right
      have : ((algebraMap k E c : E) : X.functionField) = algebraMap k X.functionField c := rfl
      rw [this, hc c hc0]
  haveI : FiniteDimensional F₀ E' := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  exact eq_of_unique_place h hh E' hhE V₁ hhV hunif hkV₁ hres huniq a haE

end KLOS.Plin

end
