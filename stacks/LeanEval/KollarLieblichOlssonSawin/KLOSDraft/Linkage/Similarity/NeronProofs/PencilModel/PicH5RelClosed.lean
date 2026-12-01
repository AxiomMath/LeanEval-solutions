module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormClosed

set_option maxSynthPendingDepth 3

/-!
# `PicH5RelClosed`: `pencilFormZero g` is closed for every binary form `g` of positive degree

(Generalisation of `isClosed_pencilFormZero`, which needs `g` to be the homogenisation of a polynomial.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

theorem eval₂_mem_of_isHomogeneous {K : Type*} [Field K] {R : Type*} [CommRing R] (φ : K →+* R)
    {g : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d) (hg : g.IsHomogeneous d) (I : Ideal R)
    (a u : R) (ha : a ∈ I) (hu : u ∈ I) : MvPolynomial.eval₂ φ ![a, u] g ∈ I := by
  rw [MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    have := hg (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Ideal.mul_mem_left
  by_cases h0 : m 0 = 0
  · have : 1 ≤ m 1 := by simp [Fin.sum_univ_two] at hdeg; omega
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem I hu _ (by omega))
  · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem I ha _ (Nat.pos_of_ne_zero h0))

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)}

theorem germ_eval₂_resAlg_mv (U : S.Opens) (x : S) (hx : x ∈ U) (v : Fin 2 → Γ(S, U))
    (g : MvPolynomial (Fin 2) K) :
    (S.presheaf.germ U x hx).hom (MvPolynomial.eval₂ (resAlg gS U) v g) =
      MvPolynomial.eval₂ (stalkAlg gS x) (fun i => (S.presheaf.germ U x hx).hom (v i)) g := by
  have hcomp : (S.presheaf.germ U x hx).hom.comp (resAlg gS U) = stalkAlg gS x := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, resAlg, stalkAlg]
    have := S.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) x hx
    exact (congrArg (fun h => h.hom (algebraMapΓ gS r)) this)
  rw [MvPolynomial.hom_eval₂, hcomp]

/-- **`pencilFormZero g` is closed** for every form `g` homogeneous of positive degree. -/
theorem isClosed_pencilFormZero_of_homogeneous {d : ℕ} (hd : 1 ≤ d) {g : MvPolynomial (Fin 2) K}
    (hg : g.IsHomogeneous d) : IsClosed (pencilFormZero L s₀ s₁ gS g) := by
  classical
  set U₁ := Stacks.NonvanishingOpen.nonvanishingOpen S L s₁ with hU₁
  set U₀ := Stacks.NonvanishingOpen.nonvanishingOpen S L s₀ with hU₀
  obtain ⟨c₁, hc₁⟩ := exists_ratio_fn (L := L) s₀ s₁
  obtain ⟨c₀, hc₀⟩ := exists_ratio_fn (L := L) s₁ s₀
  have memU : ∀ (s : Γ(L, ⊤)) (x : S),
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L s ↔ x ∉ zeroSetOf L s := fun s x => by
    rw [Stacks.NonvanishingOpen.mem_nonvanishingOpen]
    simp [zeroSetOf]
  have key1 : ∀ (x : S) (hx : x ∈ U₁), x ∈ pencilFormZero L s₀ s₁ gS g ↔
      ¬ IsUnit ((S.presheaf.germ U₁ x hx).hom
        (MvPolynomial.eval₂ (resAlg gS U₁) ![-c₁, 1] g)) := by
    intro x hx
    obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
    have hx' : x ∉ zeroSetOf L s₁ := (memU s₁ x).mp hx
    rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g d hg, germ_eval₂_resAlg_mv]
    rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at hx'
    have hbu : IsUnit (-b) := (IsLocalRing.notMem_maximalIdeal.mp (by simpa using hx'))
    have ht := hc₁ x hx e he a b ha hb
    have hv : (![a, -b] : Fin 2 → S.presheaf.stalk x) = fun i => (-b) *
        (fun i => (S.presheaf.germ U₁ x hx).hom (![-c₁, 1] i)) i := by
      funext i; fin_cases i
      · show a = (-b) * ((S.presheaf.germ U₁ x hx).hom (-c₁))
        rw [map_neg, ← ht]; ring
      · show -b = (-b) * ((S.presheaf.germ U₁ x hx).hom 1)
        rw [map_one, mul_one]
    rw [hv, eval₂_smul_of_isHomogeneous _ g d hg,
      Ideal.unit_mul_mem_iff_mem _ (hbu.pow _), ← IsLocalRing.notMem_maximalIdeal, not_not]
  have key0 : ∀ (x : S) (hx : x ∈ U₀), x ∈ pencilFormZero L s₀ s₁ gS g ↔
      ¬ IsUnit ((S.presheaf.germ U₀ x hx).hom
        (MvPolynomial.eval₂ (resAlg gS U₀) ![1, -c₀] g)) := by
    intro x hx
    obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
    have hx' : x ∉ zeroSetOf L s₀ := (memU s₀ x).mp hx
    rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g d hg, germ_eval₂_resAlg_mv]
    rw [mem_zeroSetOf_iff_of_basis s₀ x e he a ha] at hx'
    have hau : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp hx'
    have ht := hc₀ x hx e he b a hb ha
    have hv : (![a, -b] : Fin 2 → S.presheaf.stalk x) = fun i => a *
        (fun i => (S.presheaf.germ U₀ x hx).hom (![1, -c₀] i)) i := by
      funext i; fin_cases i
      · show a = a * ((S.presheaf.germ U₀ x hx).hom 1)
        rw [map_one, mul_one]
      · show -b = a * ((S.presheaf.germ U₀ x hx).hom (-c₀))
        rw [map_neg, ← ht]; ring
    rw [hv, eval₂_smul_of_isHomogeneous _ g d hg,
      Ideal.unit_mul_mem_iff_mem _ (hau.pow _), ← IsLocalRing.notMem_maximalIdeal, not_not]
  rw [← isOpen_compl_iff]
  have : (pencilFormZero L s₀ s₁ gS g)ᶜ =
      (S.basicOpen (MvPolynomial.eval₂ (resAlg gS U₁) ![-c₁, 1] g) : Set S) ∪
        (S.basicOpen (MvPolynomial.eval₂ (resAlg gS U₀) ![1, -c₀] g) : Set S) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe]
    constructor
    · intro hxT
      by_cases h1 : x ∈ zeroSetOf L s₁
      · by_cases h0 : x ∈ zeroSetOf L s₀
        · exfalso
          apply hxT
          obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
          rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g d hg]
          rw [mem_zeroSetOf_iff_of_basis s₀ x e he a ha] at h0
          rw [mem_zeroSetOf_iff_of_basis s₁ x e he b hb] at h1
          exact eval₂_mem_of_isHomogeneous _ hd hg _ _ _ h0 ((Ideal.neg_mem_iff _).mpr h1)
        · right
          have hxU : x ∈ U₀ := (memU s₀ x).mpr h0
          rw [S.mem_basicOpen _ x hxU]
          by_contra hu
          exact hxT ((key0 x hxU).mpr hu)
      · left
        have hxU : x ∈ U₁ := (memU s₁ x).mpr h1
        rw [S.mem_basicOpen _ x hxU]
        by_contra hu
        exact hxT ((key1 x hxU).mpr hu)
    · rintro (h | h) hxT
      · have hxU : x ∈ U₁ := S.basicOpen_le _ h
        exact ((key1 x hxU).mp hxT) ((S.mem_basicOpen _ x hxU).mp h)
      · have hxU : x ∈ U₀ := S.basicOpen_le _ h
        exact ((key0 x hxU).mp hxT) ((S.mem_basicOpen _ x hxU).mp h)
  rw [this]
  exact (S.basicOpen _).isOpen.union (S.basicOpen _).isOpen

/-- The dehomogenisation `g(t, 1)` of a nonzero homogeneous form is nonzero. -/
theorem dehomogEval_ne_zero {K : Type*} [Field K] {g : MvPolynomial (Fin 2) K} {d : ℕ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] g : K[X]) ≠ 0 := by
  intro h
  have h' : MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] g = 0 := by
    rw [MvPolynomial.aeval_def]; exact h
  have := Polynomial.homogenize_eq_of_isHomogeneous hg h'
  rw [Polynomial.homogenize_zero] at this
  exact hg0 this.symm

/-- An irreducible polynomial in two variables has positive total degree. -/
theorem one_le_totalDegree_of_irreducible {K : Type*} [Field K] {g : MvPolynomial (Fin 2) K}
    (hgi : Irreducible g) : 1 ≤ g.totalDegree := by
  by_contra h
  have h0 : g.totalDegree = 0 := by omega
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  apply hgi.not_isUnit
  rw [hc]
  refine (isUnit_iff_ne_zero.mpr ?_).map _
  intro h1
  rw [h1, map_zero] at hc
  exact hgi.ne_zero hc

end KLOS.Lsim

end
